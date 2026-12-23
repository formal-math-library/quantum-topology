import Canon.Lemmas.KLR.DiagramValue
import Canon.Lemmas.KLR.PieceCount
import Canon.Lemmas.KLR.UpwardRelations
import Canon.RepresentationTheory.Categorification.KLR.Diagram.Sanity
import Canon.RepresentationTheory.Categorification.KLR.TwoCategory

noncomputable section

open CategoryTheory

namespace KLR

variable {I : Type*}
variable {k : Type*} [CommRing k]

/-! ### Counting dots by height, an isotopy invariant -/

/-- The height of a word: each downward strand counts `+1` and each upward strand
counts `-1`. -/
def sanityHeight (word : Word I) : ℤ :=
  (word.map fun strand => -(strand.2 : ℤ)).sum

/-- Heights add when words are concatenated. -/
theorem sanityHeight_append (x y : Word I) :
    sanityHeight (x ++ y) = sanityHeight x + sanityHeight y := by
  unfold sanityHeight
  rw [List.map_append, List.sum_append]

/-- The top and the bottom boundary of a generator have equal height. -/
theorem sanityHeight_top (γ : Generator I) :
    sanityHeight γ.top = sanityHeight γ.bottom := by
  cases γ <;> simp [sanityHeight, Generator.top, Generator.bottom, add_comm]

/-- What one slice adds to the number of dots at height `ht`. This is `1` if the slice is
a dot and the strands to its left have total height `ht`; otherwise it is `0`. -/
def sanitySliceDots (ht : ℤ) {x y : Word I} (s : Slice x y) : ℕ :=
  match s.gen with
  | .dot _ => if sanityHeight s.left = ht then 1 else 0
  | _ => 0

/-- Counting the dots at height `ht` respects isotopy, so it is a functor from the
diagram category to the one-object category of the monoid `ℕ`. -/
def sanityDotFunctor (ht : ℤ) :
    DiagramCategory I ⥤ SingleObj (Multiplicative ℕ) :=
  CategoryTheory.Quotient.lift _
    (Paths.lift
      { obj := fun _ => SingleObj.star _
        map := fun {_ _} s => Multiplicative.ofAdd (sanitySliceDots ht s) })
    (by
      intro x y d₁ d₂ iso
      induction iso with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
      | comp _ _ ih ih' => rw [Functor.map_comp, Functor.map_comp, ih, ih']
      | exchange lw mw rw' γ δ s₁ s₂ s₃ s₄ h₁ h₂ h₃ h₄ =>
        obtain ⟨left₁, gen₁, -⟩ := h₁
        obtain ⟨left₂, gen₂, -⟩ := h₂
        obtain ⟨left₃, gen₃, -⟩ := h₃
        obtain ⟨left₄, gen₄, -⟩ := h₄
        -- the exchanged slices contribute the same, since a generator preserves the height
        have e₄₁ : sanitySliceDots ht s₄ = sanitySliceDots ht s₁ := by
          simp only [sanitySliceDots, left₁, gen₁, left₄, gen₄]
        have e₃₂ : sanitySliceDots ht s₃ = sanitySliceDots ht s₂ := by
          simp only [sanitySliceDots, left₂, gen₂, left₃, gen₃, sanityHeight_append,
            sanityHeight_top]
        have swap :
            Multiplicative.ofAdd (sanitySliceDots ht s₂) *
                (Multiplicative.ofAdd (sanitySliceDots ht s₁) * 1) =
              Multiplicative.ofAdd (sanitySliceDots ht s₄) *
                (Multiplicative.ofAdd (sanitySliceDots ht s₃) * 1) := by
          rw [e₄₁, e₃₂]
          exact mul_left_comm _ _ _
        exact swap)

/-- How many dots of a diagram lie at height `ht`. -/
def sanityDots (ht : ℤ) {x y : Word I}
    (d : DiagramCategory.mk x ⟶ DiagramCategory.mk y) : ℕ :=
  Multiplicative.toAdd ((sanityDotFunctor ht).map d)

/-- Stacking two diagrams adds their dot counts. -/
theorem sanityDots_comp (ht : ℤ) {x y z : Word I}
    (d : DiagramCategory.mk x ⟶ DiagramCategory.mk y)
    (e : DiagramCategory.mk y ⟶ DiagramCategory.mk z) :
    sanityDots ht (d ≫ e) = sanityDots ht d + sanityDots ht e := by
  rw [sanityDots, (sanityDotFunctor ht).map_comp]
  exact add_comm _ _

/-- There are no dots on an identity diagram. -/
theorem sanityDots_id (ht : ℤ) (x : Word I) :
    sanityDots ht (𝟙 (DiagramCategory.mk x)) = 0 := by
  rw [sanityDots, (sanityDotFunctor ht).map_id]
  rfl

/-- On a diagram made of one slice, the dot count is the contribution of that slice. -/
theorem sanityDots_sliceHom (ht : ℤ) {x y : Word I} (s : Slice x y) :
    sanityDots ht s.hom = sanitySliceDots ht s := by
  change Multiplicative.toAdd (Multiplicative.ofAdd (sanitySliceDots ht s) * 1) = _
  simp only [mul_one, toAdd_ofAdd]

/-! ### Placing a generator among identity strands: `gAt` -/

/-- Two slices with the same left strands, generator and right strands are equal. -/
theorem sanitySlice_ext {x y : Word I} {s t : Slice x y}
    (eleft : s.left = t.left) (egen : s.gen = t.gen)
    (eright : s.right = t.right) : s = t := by
  obtain ⟨ls, gs, rs, _, _⟩ := s
  obtain ⟨lt, gt, rt, _, _⟩ := t
  obtain rfl : ls = lt := eleft
  obtain rfl : gs = gt := egen
  obtain rfl : rs = rt := eright
  rfl

/-- Whiskering the generator `γ` by the identity strands `x` on the left and `y` on the right
gives the diagram `gAt x γ y`. -/
theorem gAt_eq_whisker_map (x y : Word I) (γ : Generator I) :
    gAt x γ y =
      (whisker x y (fun z => x ++ z ++ y) fun _ => rfl).map γ.hom := by
  have hleft := (List.append_nil x).symm
  have hmap : (whisker x y (fun z => x ++ z ++ y) fun _ => rfl).map γ.hom =
      𝟙 _ ≫ Slice.hom (Slice.whisker x y
        (⟨[], γ, [], by simp, by simp⟩ : Slice γ.bottom γ.top) rfl rfl) := rfl
  rw [hmap, Category.id_comp]
  exact congrArg Slice.hom (sanitySlice_ext hleft rfl rfl)

/-- The diagram `gAt x (.dot _) y` has a single dot, whose height is that of `x`. -/
theorem sanityDots_gAt_dot (ht : ℤ) (x y : Word I) (c : I) :
    sanityDots ht (gAt x (.dot (c, -1)) y) =
      if sanityHeight x = ht then 1 else 0 :=
  sanityDots_sliceHom ht _

/-- The diagram `gAt x (.crossing _ _) y` has no dots. -/
theorem sanityDots_gAt_crossing (ht : ℤ) (x y : Word I) (c d : I) :
    sanityDots ht (gAt x (.crossing (c, -1) (d, -1)) y) = 0 :=
  sanityDots_sliceHom ht _

/-- A strand with a dot differs from the bare strand. -/
theorem gAt_dot_ne_id (x y : Word I) (c : I) :
    gAt x (.dot (c, -1)) y ≠
      𝟙 (DiagramCategory.mk (x ++ [(c, -1)] ++ y)) := by
  intro same
  have total := congrArg (sanityDots (sanityHeight x)) same
  rw [sanityDots_gAt_dot, if_pos rfl] at total
  exact absurd (total.trans (sanityDots_id _ _)) Nat.one_ne_zero

/-- Far commutation for dots: with one dot on each of two strands, it does not matter which is
drawn lower. -/
theorem gAt_dot_comm (c d : I) :
    (gAt [] (.dot (c, -1)) [(d, -1)] ≫ gAt [(c, -1)] (.dot (d, -1)) [] :
        DiagramCategory.mk [(c, -1), (d, -1)] ⟶ DiagramCategory.mk [(c, -1), (d, -1)]) =
      gAt [(c, -1)] (.dot (d, -1)) [] ≫ gAt [] (.dot (c, -1)) [(d, -1)] := by
  let onFirst : Slice [(c, -1), (d, -1)] [(c, -1), (d, -1)] :=
    ⟨[], .dot (c, -1), [(d, -1)], rfl, rfl⟩
  let onSecond : Slice [(c, -1), (d, -1)] [(c, -1), (d, -1)] :=
    ⟨[(c, -1)], .dot (d, -1), [], rfl, rfl⟩
  exact CategoryTheory.Quotient.sound _
    (Isotopy.exchange [] [] [] (.dot (c, -1)) (.dot (d, -1))
      onFirst onSecond onSecond onFirst ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩)

/-- A dot cannot be slid through a crossing by isotopy. The two sides of the dot-slide relation
of the quiver Hecke algebra are thus distinct diagrams, and the relation has to be imposed. -/
theorem gAt_dot_crossing_ne (c d : I) :
    (gAt [] (.dot (c, -1)) [(d, -1)] ≫ gAt [] (.crossing (c, -1) (d, -1)) [] :
        DiagramCategory.mk [(c, -1), (d, -1)] ⟶ DiagramCategory.mk [(d, -1), (c, -1)]) ≠
      gAt [] (.crossing (c, -1) (d, -1)) [] ≫ gAt [(d, -1)] (.dot (c, -1)) [] := by
  intro same
  have total := ((sanityDots_comp 0 _ _).symm.trans (congrArg (sanityDots 0) same)).trans
    (sanityDots_comp 0 _ _)
  erw [sanityDots_gAt_dot, sanityDots_gAt_crossing] at total
  simp [sanityHeight] at total

/-! ### Repeated dots on a strand: `dotsAt` -/

/-- With zero dots, `dotsAt` is the identity. -/
theorem dotsAt_zero (x y : Word I) (c : I) :
    dotsAt x c y 0 = 𝟙 (DiagramCategory.mk (x ++ [(c, -1)] ++ y)) :=
  rfl

/-- With one dot, `dotsAt` is the dot generator placed between `x` and `y`. -/
theorem dotsAt_one (x y : Word I) (c : I) :
    dotsAt x c y 1 = gAt x (.dot (c, -1)) y :=
  Category.id_comp _

/-- The exponent law `y^(m+n) = y^m y^n` for the dots on a strand. -/
theorem dotsAt_add (x y : Word I) (c : I) (p q : ℕ) :
    dotsAt x c y (p + q) = dotsAt x c y p ≫ dotsAt x c y q := by
  induction q with
  | zero => exact (Category.comp_id (dotsAt x c y p)).symm
  | succ t ih =>
    have onemore := congrArg (· ≫ gAt x (.dot (c, -1)) y) ih
    exact onemore.trans (Category.assoc _ _ _)

/-- All dots of `dotsAt x c y n` lie at the height of `x`, and there are `n` of them. -/
theorem sanityDots_dotsAt (ht : ℤ) (x y : Word I) (c : I) (q : ℕ) :
    sanityDots ht (dotsAt x c y q) =
      if sanityHeight x = ht then q else 0 := by
  induction q with
  | zero =>
    rw [ite_self]
    exact sanityDots_id ht _
  | succ t ih =>
    refine (sanityDots_comp ht (dotsAt x c y t) (gAt x (.dot (c, -1)) y)).trans ?_
    erw [ih, sanityDots_gAt_dot]
    split_ifs <;> rfl

/-- The diagram `dotsAt x c y n` determines `n`: isotopy neither creates nor removes dots. -/
theorem dotsAt_injective (x y : Word I) (c : I) :
    Function.Injective (dotsAt x c y) := by
  intro p q same
  have total := congrArg (sanityDots (sanityHeight x)) same
  rw [sanityDots_dotsAt, sanityDots_dotsAt, if_pos rfl, if_pos rfl] at total
  exact total

/-! ### Dots on a pair of downward strands -/

/-- Two downward strands of colours `c` and `d`, the first carrying `q` dots. -/
def sanityFirst (c d : I) (q : ℕ) :
    DiagramCategory.mk [(c, -1), (d, -1)] ⟶ DiagramCategory.mk [(c, -1), (d, -1)] :=
  dotsAt [] c [(d, -1)] q

/-- Two downward strands of colours `c` and `d`, the second carrying `q` dots. -/
def sanitySecond (c d : I) (q : ℕ) :
    DiagramCategory.mk [(c, -1), (d, -1)] ⟶ DiagramCategory.mk [(c, -1), (d, -1)] :=
  dotsAt [(c, -1)] d [] q

/-- Two downward strands, the first carrying `p` dots and the second `q` dots. -/
def sanityDots2 (c d : I) (p q : ℕ) :
    DiagramCategory.mk [(c, -1), (d, -1)] ⟶ DiagramCategory.mk [(c, -1), (d, -1)] :=
  sanityFirst c d p ≫ sanitySecond c d q

/-- The exponent law on the first strand. -/
theorem sanityFirst_add (c d : I) (p q : ℕ) :
    sanityFirst c d (p + q) = sanityFirst c d p ≫ sanityFirst c d q :=
  dotsAt_add [] [(d, -1)] c p q

/-- The exponent law on the second strand. -/
theorem sanitySecond_add (c d : I) (p q : ℕ) :
    sanitySecond c d (p + q) = sanitySecond c d p ≫ sanitySecond c d q :=
  dotsAt_add [(c, -1)] [] d p q

/-- `sanityFirst` with zero dots is the identity. -/
theorem sanityFirst_zero (c d : I) : sanityFirst c d 0 = 𝟙 _ :=
  rfl

/-- `sanitySecond` with zero dots is the identity. -/
theorem sanitySecond_zero (c d : I) : sanitySecond c d 0 = 𝟙 _ :=
  rfl

/-- A single dot on each strand may be drawn in either order. -/
theorem sanityFirst_one_comm (c d : I) :
    sanityFirst c d 1 ≫ sanitySecond c d 1 =
      sanitySecond c d 1 ≫ sanityFirst c d 1 := by
  have one₁ : sanityFirst c d 1 = gAt [] (.dot (c, -1)) [(d, -1)] :=
    dotsAt_one [] [(d, -1)] c
  have one₂ : sanitySecond c d 1 = gAt [(c, -1)] (.dot (d, -1)) [] :=
    dotsAt_one [(c, -1)] [] d
  rw [one₁, one₂]
  exact gAt_dot_comm c d

/-- Far commutation for any number of dots on each of the two strands. -/
theorem dotsAt_comm (c d : I) (p q : ℕ) :
    sanityFirst c d p ≫ sanitySecond c d q =
      sanitySecond c d q ≫ sanityFirst c d p := by
  -- first move a single dot of the first strand past all dots of the second
  have pass : ∀ m : ℕ, sanityFirst c d 1 ≫ sanitySecond c d m =
      sanitySecond c d m ≫ sanityFirst c d 1 := by
    intro m
    induction m with
    | zero => rw [sanitySecond_zero, Category.comp_id, Category.id_comp]
    | succ t ih =>
      rw [sanitySecond_add, ← Category.assoc, ih, Category.assoc, sanityFirst_one_comm,
        Category.assoc]
  induction p with
  | zero => rw [sanityFirst_zero, Category.comp_id, Category.id_comp]
  | succ t ih =>
    rw [sanityFirst_add, Category.assoc, pass q, ← Category.assoc, ih, Category.assoc]

/-- `sanityFirst` has all its dots at height `0`. -/
theorem sanityDots_first (ht : ℤ) (c d : I) (q : ℕ) :
    sanityDots ht (sanityFirst c d q) = if ht = 0 then q else 0 := by
  refine (sanityDots_dotsAt ht [] [(d, -1)] c q).trans ?_
  simp [sanityHeight, eq_comm]

/-- `sanitySecond` has all its dots at height `1`. -/
theorem sanityDots_second (ht : ℤ) (c d : I) (q : ℕ) :
    sanityDots ht (sanitySecond c d q) = if ht = 1 then q else 0 := by
  refine (sanityDots_dotsAt ht [(c, -1)] [] d q).trans ?_
  simp [sanityHeight, eq_comm]

/-- Isotopy cannot move a dot from the first strand to the second. -/
theorem dotsAt_first_ne_second (c d : I) :
    sanityFirst c d 1 ≠ sanitySecond c d 1 := by
  intro same
  have total := congrArg (sanityDots 0) same
  simp [sanityDots_first, sanityDots_second] at total

/-- Monomials in the two dots multiply by adding exponents. -/
theorem sanityDots2_comp (c d : I) (p q p' q' : ℕ) :
    sanityDots2 c d p q ≫ sanityDots2 c d p' q' =
      sanityDots2 c d (p + p') (q + q') := by
  unfold sanityDots2
  rw [sanityFirst_add, sanitySecond_add, Category.assoc, Category.assoc,
    ← Category.assoc (sanitySecond c d q), ← dotsAt_comm c d p' q, Category.assoc]

/-- A monomial in the two dots determines both of its exponents. -/
theorem sanityDots2_injective (c d : I) {p q p' q' : ℕ}
    (same : sanityDots2 c d p q = sanityDots2 c d p' q') :
    p = p' ∧ q = q' := by
  have total : ∀ (ht : ℤ) (m n : ℕ), sanityDots ht (sanityDots2 c d m n) =
      (if ht = 0 then m else 0) + (if ht = 1 then n else 0) := by
    intro ht m n
    rw [sanityDots2, sanityDots_comp, sanityDots_first, sanityDots_second]
  constructor
  · simpa [total] using congrArg (sanityDots 0) same
  · simpa [total] using congrArg (sanityDots 1) same

/-! ### Diagrams as basis vectors: `lin` -/

/-- A 2-morphism of the linearised diagram category is a combination of diagrams; this
is the coefficient with which the diagram `d` occurs in it. -/
def sanityCoeff {x y : Word I} (φ : LocalHom k x y)
    (d : DiagramCategory.mk x ⟶ DiagramCategory.mk y) : k :=
  (show (DiagramCategory.mk x ⟶ DiagramCategory.mk y) →₀ k from φ) d

open scoped Classical in
/-- The coefficients of `lin k d` are those of a basis vector: `1` at the diagram `d` and `0`
elsewhere. -/
theorem lin_coeff {x y : Word I}
    (d e : DiagramCategory.mk x ⟶ DiagramCategory.mk y) :
    sanityCoeff (lin k d) e = if d = e then 1 else 0 :=
  Finsupp.single_apply

/-- If the ring `k` is nontrivial, then `lin k` sends distinct diagrams to distinct vectors. -/
theorem lin_injective [Nontrivial k] {x y : Word I} :
    Function.Injective
      (lin k : (DiagramCategory.mk x ⟶ DiagramCategory.mk y) → LocalHom k x y) := by
  intro _ _ same
  exact Finsupp.single_left_injective one_ne_zero same

/-- Degenerate case: over the zero ring, `lin k d` vanishes for every diagram `d`, so that `lin`
cannot tell diagrams apart. -/
theorem lin_eq_zero_of_subsingleton [Subsingleton k] {x y : Word I}
    (d : DiagramCategory.mk x ⟶ DiagramCategory.mk y) : lin k d = 0 := by
  have collapse : (1 : k) = 0 := Subsingleton.elim _ _
  exact (congrArg (Finsupp.single d) collapse).trans (Finsupp.single_zero d)

/-- Under `lin`, stacking of diagrams becomes composition of 2-morphisms. -/
theorem lin_comp {x y z : Word I}
    (d : DiagramCategory.mk x ⟶ DiagramCategory.mk y)
    (e : DiagramCategory.mk y ⟶ DiagramCategory.mk z) :
    lin k (d ≫ e) = lin k d ≫ lin k e := by
  have scalar := congrArg (Finsupp.single (d ≫ e)) (one_mul (1 : k))
  have stack := Free.single_comp_single k (DiagramCategory I) d e 1 1
  exact (stack.trans scalar).symm

/-- The basis vector of an identity diagram is an identity 2-morphism. -/
theorem lin_id (x : Word I) :
    lin k (𝟙 (DiagramCategory.mk x)) =
      𝟙 (Free.of k (DiagramCategory.mk x)) :=
  rfl

/-- Spanning: every 2-morphism of the linearised diagram category is the linear combination of
the vectors `lin k d` given by its coefficients. -/
theorem localHom_eq_sum_lin {x y : Word I} (φ : LocalHom k x y) :
    φ = ∑ d ∈ (show (DiagramCategory.mk x ⟶ DiagramCategory.mk y) →₀ k from φ).support,
      sanityCoeff φ d • lin k d := by
  have expand := Finsupp.sum_single
    (show (DiagramCategory.mk x ⟶ DiagramCategory.mk y) →₀ k from φ)
  refine expand.symm.trans (Finset.sum_congr rfl ?_)
  intro d _
  exact (Finsupp.smul_single_one d _).symm

/-- If `k` is nontrivial, a dot and the identity remain different after linearisation. -/
theorem lin_dot_ne_id [Nontrivial k] (x y : Word I) (c : I) :
    lin k (gAt x (.dot (c, -1)) y) ≠
      𝟙 (Free.of k (DiagramCategory.mk (x ++ [(c, -1)] ++ y))) := by
  refine fun same => gAt_dot_ne_id x y c ?_
  exact lin_injective same

/-! ### `polyDots`: evaluating a polynomial at the dots of two strands -/

/-- A sum weighted by the coefficients of a polynomial may be taken over any index set
that contains the support. -/
theorem sanitySum_support {x y : Word I} (f : MvPolynomial (Fin 2) k)
    (G : (Fin 2 →₀ ℕ) → LocalHom k x y) {s : Finset (Fin 2 →₀ ℕ)}
    (sub : f.support ⊆ s) :
    ∑ e ∈ f.support, f.coeff e • G e = ∑ e ∈ s, f.coeff e • G e := by
  apply Finset.sum_subset sub
  intro e _ out
  rw [MvPolynomial.notMem_support_iff.mp out, zero_smul]

/-- The weighted sum is additive in the polynomial. -/
theorem sanitySum_add {x y : Word I} (f g : MvPolynomial (Fin 2) k)
    (G : (Fin 2 →₀ ℕ) → LocalHom k x y) :
    ∑ e ∈ (f + g).support, (f + g).coeff e • G e =
      ∑ e ∈ f.support, f.coeff e • G e + ∑ e ∈ g.support, g.coeff e • G e := by
  classical
  have onF := sanitySum_support f G (s := f.support ∪ g.support) Finset.subset_union_left
  have onG := sanitySum_support g G (s := f.support ∪ g.support) Finset.subset_union_right
  calc
    _ = ∑ e ∈ f.support ∪ g.support, (f + g).coeff e • G e :=
      sanitySum_support (f + g) G (s := f.support ∪ g.support) MvPolynomial.support_add
    _ = ∑ e ∈ f.support ∪ g.support, (f.coeff e • G e + g.coeff e • G e) :=
      Finset.sum_congr rfl fun e _ => by rw [MvPolynomial.coeff_add, add_smul]
    _ = _ := by rw [Finset.sum_add_distrib, ← onF, ← onG]

/-- The weighted sum respects multiplication of the polynomial by a scalar. -/
theorem sanitySum_smul {x y : Word I} (r : k) (f : MvPolynomial (Fin 2) k)
    (G : (Fin 2 →₀ ℕ) → LocalHom k x y) :
    ∑ e ∈ (r • f).support, (r • f).coeff e • G e =
      r • ∑ e ∈ f.support, f.coeff e • G e := by
  rw [sanitySum_support (r • f) G (s := f.support) MvPolynomial.support_smul,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

/-- For a monomial the weighted sum has a single term. -/
theorem sanitySum_monomial {x y : Word I} (e₀ : Fin 2 →₀ ℕ) (r : k)
    (G : (Fin 2 →₀ ℕ) → LocalHom k x y) :
    ∑ e ∈ (MvPolynomial.monomial e₀ r).support,
      (MvPolynomial.monomial e₀ r).coeff e • G e = r • G e₀ := by
  classical
  have only := sanitySum_support (MvPolynomial.monomial e₀ r) G
    MvPolynomial.support_monomial_subset
  refine only.trans ?_
  rw [Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

/-- `polyDots` is additive in the polynomial. -/
theorem polyDots_add (c d : I) (f g : MvPolynomial (Fin 2) k) :
    polyDots (-1) c d (f + g) =
      polyDots (-1) c d f + polyDots (-1) c d g :=
  sanitySum_add f g fun e => lin k (sanityDots2 c d (e 0) (e 1))

/-- `polyDots` respects multiplication by elements of `k`. -/
theorem polyDots_smul (c d : I) (r : k) (f : MvPolynomial (Fin 2) k) :
    polyDots (-1) c d (r • f) = r • polyDots (-1) c d f :=
  sanitySum_smul r f fun e => lin k (sanityDots2 c d (e 0) (e 1))

/-- On the monomial `r u^a v^b`, `polyDots` is `r` times the diagram whose first strand carries
`a` dots and whose second strand carries `b` dots. -/
theorem polyDots_monomial (c d : I) (e : Fin 2 →₀ ℕ) (r : k) :
    polyDots (-1) c d (MvPolynomial.monomial e r) =
      r • lin k (sanityDots2 c d (e 0) (e 1)) :=
  sanitySum_monomial e r fun t => lin k (sanityDots2 c d (t 0) (t 1))

/-- On a constant `r`, `polyDots` is `r` times the identity of the pair of strands. -/
theorem polyDots_C (c d : I) (r : k) :
    polyDots (-1) c d (MvPolynomial.C r) =
      r • 𝟙 (Free.of k (DiagramCategory.mk [(c, -1), (d, -1)])) := by
  have bare : sanityDots2 c d 0 0 = 𝟙 _ := by
    rw [sanityDots2, sanityFirst_zero, sanitySecond_zero, Category.comp_id]
  refine (polyDots_monomial c d 0 r).trans ?_
  refine congrArg (r • ·) ?_
  exact congrArg (lin k) bare

/-- `polyDots` takes the variable `X 0` to a single dot on the first strand. -/
theorem polyDots_X_zero (c d : I) :
    polyDots (k := k) (-1) c d (MvPolynomial.X 0) =
      lin k (w := [(c, -1), (d, -1)]) (w' := [(c, -1), (d, -1)])
        (gAt [] (.dot (c, -1)) [(d, -1)]) := by
  refine (polyDots_monomial c d (Finsupp.single 0 1) (1 : k)).trans ?_
  refine (one_smul k _).trans ?_
  refine congrArg (lin k) ?_
  rw [sanityDots2, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide), sanitySecond_zero, Category.comp_id]
  exact dotsAt_one [] [(d, -1)] c

/-- `polyDots` takes the variable `X 1` to a single dot on the second strand. -/
theorem polyDots_X_one (c d : I) :
    polyDots (k := k) (-1) c d (MvPolynomial.X 1) =
      lin k (w := [(c, -1), (d, -1)]) (w' := [(c, -1), (d, -1)])
        (gAt [(c, -1)] (.dot (d, -1)) []) := by
  refine (polyDots_monomial c d (Finsupp.single 1 1) (1 : k)).trans ?_
  refine (one_smul k _).trans ?_
  refine congrArg (lin k) ?_
  rw [sanityDots2, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide), sanityFirst_zero, Category.id_comp]
  exact dotsAt_one [(c, -1)] [] d

/-- `polyDots` turns products into composites. Since its values at constants and at `X 0`, `X 1`
are known, `polyDots (-1) c d` is therefore evaluation of polynomials at the two dots, which
commute. -/
theorem polyDots_mul (c d : I) (f g : MvPolynomial (Fin 2) k) :
    polyDots (-1) c d (f * g) =
      polyDots (-1) c d f ≫ polyDots (-1) c d g := by
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, polyDots_add, polyDots_add, ih₁, ih₂, Preadditive.add_comp]
  | monomial e r =>
    induction g using MvPolynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, polyDots_add, polyDots_add, ih₁, ih₂, Preadditive.comp_add]
    | monomial e' r' =>
      rw [MvPolynomial.monomial_mul, polyDots_monomial, polyDots_monomial,
        polyDots_monomial, Linear.smul_comp, Linear.comp_smul, ← lin_comp,
        sanityDots2_comp, smul_smul]
      rfl

/-- Reading off coefficients: the diagram with `a` dots on the first strand and `b` dots on the
second occurs in `polyDots (-1) c d f` with the coefficient of `u^a v^b` in `f`. -/
theorem polyDots_coeff (c d : I) (f : MvPolynomial (Fin 2) k) (e : Fin 2 →₀ ℕ) :
    sanityCoeff (polyDots (-1) c d f) (sanityDots2 c d (e 0) (e 1)) =
      f.coeff e := by
  classical
  -- distinct exponents give distinct diagrams
  have diagram_iff : ∀ t : Fin 2 →₀ ℕ,
      sanityDots2 c d (t 0) (t 1) = sanityDots2 c d (e 0) (e 1) ↔ t = e := by
    intro t
    constructor
    · intro same
      obtain ⟨same₀, same₁⟩ := sanityDots2_injective c d same
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨same₀, same₁⟩)
    · intro same
      rw [same]
  have scale : ∀ t : Fin 2 →₀ ℕ,
      sanityCoeff (f.coeff t • lin k (sanityDots2 c d (t 0) (t 1)))
          (sanityDots2 c d (e 0) (e 1)) =
        f.coeff t * sanityCoeff (lin k (sanityDots2 c d (t 0) (t 1)))
          (sanityDots2 c d (e 0) (e 1)) :=
    fun _ => rfl
  have entry : ∀ t : Fin 2 →₀ ℕ,
      sanityCoeff (f.coeff t • lin k (sanityDots2 c d (t 0) (t 1)))
        (sanityDots2 c d (e 0) (e 1)) = if t = e then f.coeff t else 0 := by
    intro t
    rw [scale t, lin_coeff]
    by_cases hit : t = e
    · rw [if_pos ((diagram_iff t).mpr hit), if_pos hit, mul_one]
    · rw [if_neg (mt (diagram_iff t).mp hit), if_neg hit, mul_zero]
  have expand : sanityCoeff (polyDots (-1) c d f) (sanityDots2 c d (e 0) (e 1)) =
      ∑ t ∈ f.support, sanityCoeff (f.coeff t • lin k (sanityDots2 c d (t 0) (t 1)))
        (sanityDots2 c d (e 0) (e 1)) :=
    Finsupp.finsetSum_apply _ _ _
  rw [expand, Finset.sum_congr rfl fun t _ => entry t, Finset.sum_ite_eq' f.support e]
  split_ifs with mem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp mem).symm

/-- The two dots are algebraically independent in the free diagram category: the map
`polyDots (-1) c d` is injective. -/
theorem polyDots_injective (c d : I) :
    Function.Injective (polyDots (k := k) (-1) c d) := by
  intro f g same
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [← polyDots_coeff c d f e, same, polyDots_coeff c d g e]

/-! ### Downward strands with the colours `c`, `d`, `c` -/

/-- The diagram on downward strands `c`, `d`, `c` with `q` dots on the first strand. -/
def sanityOuter1 (c d : I) (q : ℕ) :
    DiagramCategory.mk [(c, -1), (d, -1), (c, -1)] ⟶
      DiagramCategory.mk [(c, -1), (d, -1), (c, -1)] :=
  dotsAt [] c [(d, -1), (c, -1)] q

/-- The diagram on downward strands `c`, `d`, `c` with `q` dots on the middle strand. -/
def sanityMiddle (c d : I) (q : ℕ) :
    DiagramCategory.mk [(c, -1), (d, -1), (c, -1)] ⟶
      DiagramCategory.mk [(c, -1), (d, -1), (c, -1)] :=
  dotsAt [(c, -1)] d [(c, -1)] q

/-- The diagram on downward strands `c`, `d`, `c` with `q` dots on the last strand. -/
def sanityOuter3 (c d : I) (q : ℕ) :
    DiagramCategory.mk [(c, -1), (d, -1), (c, -1)] ⟶
      DiagramCategory.mk [(c, -1), (d, -1), (c, -1)] :=
  dotsAt [(c, -1), (d, -1)] c [] q

/-- The diagram with `p` dots on the first, `q` on the middle and `r` on the last strand,
drawn from the bottom up in that order. -/
def sanityDots3 (c d : I) (p q r : ℕ) :
    DiagramCategory.mk [(c, -1), (d, -1), (c, -1)] ⟶
      DiagramCategory.mk [(c, -1), (d, -1), (c, -1)] :=
  sanityOuter1 c d p ≫ sanityMiddle c d q ≫ sanityOuter3 c d r

/-- The exponent law on the first of the three strands. -/
theorem sanityOuter1_add (c d : I) (p q : ℕ) :
    sanityOuter1 c d (p + q) = sanityOuter1 c d p ≫ sanityOuter1 c d q :=
  dotsAt_add [] [(d, -1), (c, -1)] c p q

/-- The exponent law on the last of the three strands. -/
theorem sanityOuter3_add (c d : I) (p q : ℕ) :
    sanityOuter3 c d (p + q) = sanityOuter3 c d p ≫ sanityOuter3 c d q :=
  dotsAt_add [(c, -1), (d, -1)] [] c p q

/-- A dot put on the first strand from below raises the first exponent by one. -/
theorem sanityDots3_first (c d : I) (p q r : ℕ) :
    sanityOuter1 c d 1 ≫ sanityDots3 c d p q r =
      sanityDots3 c d (1 + p) q r := by
  unfold sanityDots3
  rw [sanityOuter1_add c d 1 p, Category.assoc]

/-- A dot put on the last strand from above raises the last exponent by one. -/
theorem sanityDots3_last (c d : I) (p q r : ℕ) :
    sanityDots3 c d p q r ≫ sanityOuter3 c d 1 =
      sanityDots3 c d p q (r + 1) := by
  unfold sanityDots3
  rw [sanityOuter3_add c d r 1, Category.assoc, Category.assoc]

/-- Three strands without dots form the identity diagram. -/
theorem sanityDots3_zero (c d : I) :
    sanityDots3 c d 0 0 0 = 𝟙 _ := by
  refine (Category.id_comp (sanityMiddle c d 0 ≫ sanityOuter3 c d 0)).trans ?_
  exact Category.id_comp (sanityOuter3 c d 0)

/-- The case where the middle and last strands carry no dot. -/
theorem sanityDots3_first_only (c d : I) (p : ℕ) :
    sanityDots3 c d p 0 0 = sanityOuter1 c d p := by
  have bare : sanityMiddle c d 0 ≫ sanityOuter3 c d 0 = 𝟙 _ :=
    Category.id_comp (sanityOuter3 c d 0)
  rw [sanityDots3, bare, Category.comp_id]

/-- The case where the first and middle strands carry no dot. -/
theorem sanityDots3_last_only (c d : I) (r : ℕ) :
    sanityDots3 c d 0 0 r = sanityOuter3 c d r := by
  refine (Category.id_comp (sanityMiddle c d 0 ≫ sanityOuter3 c d r)).trans ?_
  exact Category.id_comp (sanityOuter3 c d r)

/-- Dots on the first, middle and last strand are counted at height `0`, `1` and `2`
respectively. -/
theorem sanityDots_dots3 (ht : ℤ) (c d : I) (p q r : ℕ) :
    sanityDots ht (sanityDots3 c d p q r) =
      (if ht = 0 then p else 0) +
        ((if ht = 1 then q else 0) + if ht = 2 then r else 0) := by
  have onFirst : sanityDots ht (sanityOuter1 c d p) = if ht = 0 then p else 0 := by
    refine (sanityDots_dotsAt ht [] [(d, -1), (c, -1)] c p).trans ?_
    simp [sanityHeight, eq_comm]
  have onMiddle : sanityDots ht (sanityMiddle c d q) = if ht = 1 then q else 0 := by
    refine (sanityDots_dotsAt ht [(c, -1)] [(c, -1)] d q).trans ?_
    simp [sanityHeight, eq_comm]
  have onLast : sanityDots ht (sanityOuter3 c d r) = if ht = 2 then r else 0 := by
    refine (sanityDots_dotsAt ht [(c, -1), (d, -1)] [] c r).trans ?_
    simp [sanityHeight, eq_comm]
  rw [sanityDots3, sanityDots_comp, sanityDots_comp, onFirst, onMiddle, onLast]

/-- The two outer strands share the colour `c`, yet a dot on the first of them and a dot on the
last of them are different diagrams. -/
theorem dotsAt_first_ne_last (c d : I) :
    sanityOuter1 c d 1 ≠ sanityOuter3 c d 1 := by
  intro same
  have total : sanityDots 0 (sanityDots3 c d 1 0 0) =
      sanityDots 0 (sanityDots3 c d 0 0 1) := by
    rw [sanityDots3_first_only, sanityDots3_last_only, same]
  rw [sanityDots_dots3, sanityDots_dots3] at total
  simp at total

/-! ### `braidCorrection`: a divided difference in the dots of the outer strands -/

/-- `f(y₁, y₂)`, that is, `f` evaluated at the dot of the first strand and the dot of the
middle strand. -/
def sanityPoly12 (c d : I) (f : MvPolynomial (Fin 2) k) :
    LocalHom k [(c, -1), (d, -1), (c, -1)] [(c, -1), (d, -1), (c, -1)] :=
  ∑ e ∈ f.support, f.coeff e • lin k (sanityDots3 c d (e 0) (e 1) 0)

/-- `f(y₃, y₂)`, that is, `f` evaluated at the dot of the last strand and the dot of the
middle strand, in this order. -/
def sanityPoly32 (c d : I) (f : MvPolynomial (Fin 2) k) :
    LocalHom k [(c, -1), (d, -1), (c, -1)] [(c, -1), (d, -1), (c, -1)] :=
  ∑ e ∈ f.support, f.coeff e • lin k (sanityDots3 c d 0 (e 1) (e 0))

/-- `braidCorrection` expanded monomial by monomial, with each coefficient taken out of
the inner sum. -/
theorem sanityBraidCorrection_eq (c d : I) (f : MvPolynomial (Fin 2) k) :
    braidCorrection (-1) c d f =
      ∑ e ∈ f.support, f.coeff e •
        ∑ t ∈ Finset.range (e 0), lin k (sanityDots3 c d (e 0 - 1 - t) (e 1) t) := by
  refine Finset.sum_congr rfl ?_
  intro e _
  exact Finset.smul_sum.symm

/-- The correction of a sum of polynomials is the sum of their corrections. -/
theorem braidCorrection_add (c d : I) (f g : MvPolynomial (Fin 2) k) :
    braidCorrection (-1) c d (f + g) =
      braidCorrection (-1) c d f + braidCorrection (-1) c d g := by
  refine (sanityBraidCorrection_eq c d (f + g)).trans ?_
  rw [sanityBraidCorrection_eq c d f, sanityBraidCorrection_eq c d g]
  exact sanitySum_add f g _

/-- Scalars can be taken out of `braidCorrection`. -/
theorem braidCorrection_smul (c d : I) (r : k) (f : MvPolynomial (Fin 2) k) :
    braidCorrection (-1) c d (r • f) =
      r • braidCorrection (-1) c d f := by
  refine (sanityBraidCorrection_eq c d (r • f)).trans ?_
  rw [sanityBraidCorrection_eq c d f]
  exact sanitySum_smul r f _

/-- The correction of the monomial `r u^a v^b`: it is `r y₂^b` times the divided difference
`(y₁^a - y₃^a) / (y₁ - y₃)`, that is, `r` times the sum of all `y₁^s y₂^b y₃^t` for which
`s + t = a - 1`. -/
theorem braidCorrection_monomial (c d : I) (e : Fin 2 →₀ ℕ) (r : k) :
    braidCorrection (-1) c d (MvPolynomial.monomial e r) =
      r • ∑ s ∈ Finset.range (e 0),
        lin k (sanityDots3 c d (e 0 - 1 - s) (e 1) s) := by
  refine (sanityBraidCorrection_eq c d (MvPolynomial.monomial e r)).trans ?_
  exact sanitySum_monomial e r _

/-- Constants are not corrected. -/
theorem braidCorrection_C (c d : I) (r : k) :
    braidCorrection (-1) c d (MvPolynomial.C r) = 0 := by
  refine (braidCorrection_monomial c d 0 r).trans ?_
  rw [Finsupp.zero_apply, Finset.range_zero, Finset.sum_empty, smul_zero]

/-- The second variable is not corrected: when `Q` is free of its first variable, the difference
`Q(y₁, y₂) - Q(y₃, y₂)` is zero. -/
theorem braidCorrection_X_one (c d : I) :
    braidCorrection (k := k) (-1) c d (MvPolynomial.X 1) = 0 := by
  refine (braidCorrection_monomial c d (Finsupp.single 1 1) (1 : k)).trans ?_
  rw [Finsupp.single_eq_of_ne (by decide), Finset.range_zero, Finset.sum_empty, smul_zero]

/-- The correction of the first variable is the identity, as `(y₁ - y₃) / (y₁ - y₃) = 1`. -/
theorem braidCorrection_X_zero (c d : I) :
    braidCorrection (k := k) (-1) c d (MvPolynomial.X 0) =
      𝟙 (Free.of k (DiagramCategory.mk [(c, -1), (d, -1), (c, -1)])) := by
  have bare := sanityDots3_zero c d
  refine (braidCorrection_monomial c d (Finsupp.single 0 1) (1 : k)).trans ?_
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), Finset.sum_range_one, one_smul]
  exact congrArg (lin k) bare

/-- For the square of the first variable one gets `(y₁² - y₃²) / (y₁ - y₃) = y₁ + y₃`: a dot on
the first strand plus a dot on the last. -/
theorem braidCorrection_X_zero_sq (c d : I) :
    braidCorrection (k := k) (-1) c d (MvPolynomial.X 0 ^ 2) =
      lin k (sanityOuter1 c d 1) + lin k (sanityOuter3 c d 1) := by
  rw [MvPolynomial.X_pow_eq_monomial, braidCorrection_monomial]
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
  rw [Finset.sum_range_succ, Finset.sum_range_one, one_smul]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg (lin k) (sanityDots3_first_only c d 1)
  · exact congrArg (lin k) (sanityDots3_last_only c d 1)

/-- What characterises the divided difference: writing `∂f` for `braidCorrection (-1) c d f`, one
has `y₁ ∘ ∂f - ∂f ∘ y₃ = f(y₁, y₂) - f(y₃, y₂)`. So `∂Q` is the term
`(Q(y₁, y₂) - Q(y₃, y₂)) / (y₁ - y₃)` on the right of the corrected braid relation. -/
theorem braidCorrection_dividedDifference (c d : I) (f : MvPolynomial (Fin 2) k) :
    lin k (sanityOuter1 c d 1) ≫ braidCorrection (-1) c d f -
        braidCorrection (-1) c d f ≫ lin k (sanityOuter3 c d 1) =
      sanityPoly12 c d f - sanityPoly32 c d f := by
  induction f using MvPolynomial.induction_on' with
  | monomial e r =>
    -- each summand is a difference of two consecutive terms, so the sum telescopes
    have telescope : ∀ s ∈ Finset.range (e 0),
        lin k (sanityOuter1 c d 1) ≫
              lin k (sanityDots3 c d (e 0 - 1 - s) (e 1) s) -
            lin k (sanityDots3 c d (e 0 - 1 - s) (e 1) s) ≫
              lin k (sanityOuter3 c d 1) =
          lin k (sanityDots3 c d (e 0 - s) (e 1) s) -
            lin k (sanityDots3 c d (e 0 - (s + 1)) (e 1) (s + 1)) := by
      intro s mem
      have below : s < e 0 := Finset.mem_range.mp mem
      have raise : 1 + (e 0 - 1 - s) = e 0 - s := by omega
      have regroup : e 0 - 1 - s = e 0 - (s + 1) := by omega
      rw [← lin_comp, ← lin_comp, sanityDots3_first, sanityDots3_last, raise, regroup]
    have at12 : sanityPoly12 c d (MvPolynomial.monomial e r) =
        r • lin k (sanityDots3 c d (e 0) (e 1) 0) :=
      sanitySum_monomial e r _
    have at32 : sanityPoly32 c d (MvPolynomial.monomial e r) =
        r • lin k (sanityDots3 c d 0 (e 1) (e 0)) :=
      sanitySum_monomial e r _
    rw [at12, at32, braidCorrection_monomial]
    rw [Linear.comp_smul, Linear.smul_comp, ← smul_sub, ← smul_sub]
    rw [Preadditive.comp_sum, Preadditive.sum_comp,
      ← Finset.sum_sub_distrib]
    refine congrArg (r • ·) ?_
    rw [Finset.sum_congr rfl telescope,
      Finset.sum_range_sub'
        (fun s => lin k (sanityDots3 c d (e 0 - s) (e 1) s)) (e 0),
      Nat.sub_zero, Nat.sub_self]
  | add f₁ f₂ ih₁ ih₂ =>
    have at12 : sanityPoly12 c d (f₁ + f₂) = sanityPoly12 c d f₁ + sanityPoly12 c d f₂ :=
      sanitySum_add f₁ f₂ _
    have at32 : sanityPoly32 c d (f₁ + f₂) = sanityPoly32 c d f₁ + sanityPoly32 c d f₂ :=
      sanitySum_add f₁ f₂ _
    rw [at12, at32, braidCorrection_add, Preadditive.comp_add, Preadditive.add_comp,
      add_sub_add_comm, ih₁, ih₂, add_sub_add_comm]

/-! ### The parameter polynomials of the quiver Hecke relations -/

/-- Sliding a dot through a crossing changes the vector: before any relation is imposed, the
difference of the two sides, which relation (c) of the quiver Hecke algebra declares to be the
identity or zero, is nonzero. -/
theorem lin_dot_slide_ne [Nontrivial k] (c d : I) :
    lin k (w := [(c, -1), (d, -1)]) (w' := [(d, -1), (c, -1)])
        (gAt [] (.dot (c, -1)) [(d, -1)] ≫
          gAt [] (.crossing (c, -1) (d, -1)) []) -
      lin k (w := [(c, -1), (d, -1)]) (w' := [(d, -1), (c, -1)])
        (gAt [] (.crossing (c, -1) (d, -1)) [] ≫
          gAt [(d, -1)] (.dot (c, -1)) []) ≠ 0 := by
  refine sub_ne_zero.mpr ?_
  intro same
  exact gAt_dot_crossing_ne c d (lin_injective same)

/-- For `Q(u, v) = a u + b v`, the simply laced case, the quadratic relation
`ψ² = Q(y₁, y₂)` has right-hand side `a y₁ + b y₂`. -/
theorem polyDots_simplyLaced (c d : I) (a b : k) :
    polyDots (-1) c d
        (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) =
      a • lin k (sanityFirst c d 1) + b • lin k (sanitySecond c d 1) := by
  have onFirst : polyDots (k := k) (-1) c d (MvPolynomial.X 0) =
      lin k (sanityFirst c d 1) := by
    refine (polyDots_X_zero c d).trans ?_
    refine congrArg (lin k) ?_
    exact (dotsAt_one [] [(d, -1)] c).symm
  have onSecond : polyDots (k := k) (-1) c d (MvPolynomial.X 1) =
      lin k (sanitySecond c d 1) := by
    refine (polyDots_X_one c d).trans ?_
    refine congrArg (lin k) ?_
    exact (dotsAt_one [(c, -1)] [] d).symm
  rw [polyDots_add, MvPolynomial.C_mul', MvPolynomial.C_mul', polyDots_smul, polyDots_smul]
  exact congrArg₂ (· + ·) (congrArg (a • ·) onFirst) (congrArg (b • ·) onSecond)

/-- For `Q(u, v) = a u + b v`, the simply laced case, one has
`(Q(y₁, y₂) - Q(y₃, y₂)) / (y₁ - y₃) = a`: the correction of the braid relation is the scalar
`a` in front of `u`. -/
theorem braidCorrection_simplyLaced (c d : I) (a b : k) :
    braidCorrection (-1) c d
        (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) =
      a • 𝟙 (Free.of k (DiagramCategory.mk [(c, -1), (d, -1), (c, -1)])) := by
  rw [MvPolynomial.C_mul', MvPolynomial.C_mul', braidCorrection_add, braidCorrection_smul,
    braidCorrection_smul, braidCorrection_X_one, smul_zero, add_zero, braidCorrection_X_zero]

/-- For `Q(u, v) = a u² + b v`, the doubly laced case, the correction of the braid relation
is `a (y₁ + y₃)`. -/
theorem braidCorrection_doublyLaced (c d : I) (a b : k) :
    braidCorrection (-1) c d
        (MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C b * MvPolynomial.X 1) =
      a • (lin k (sanityOuter1 c d 1) + lin k (sanityOuter3 c d 1)) := by
  rw [MvPolynomial.C_mul', MvPolynomial.C_mul', braidCorrection_add, braidCorrection_smul,
    braidCorrection_smul, braidCorrection_X_one, smul_zero, add_zero, braidCorrection_X_zero_sq]

/-- Over a nontrivial ring the first variable has a nonzero correction; the corrected braid
relation is therefore not the plain one. -/
theorem braidCorrection_X_zero_ne_zero [Nontrivial k] (c d : I) :
    braidCorrection (k := k) (-1) c d (MvPolynomial.X 0) ≠ 0 := by
  intro vanish
  rw [braidCorrection_X_zero] at vanish
  exact one_ne_zero (α := k) (Finsupp.single_eq_zero.1 vanish)

/-- Doubling the dot of the first strand does not give the correction of `u²`, because dots on
the two outer strands are distinct diagrams. -/
theorem braidCorrection_X_zero_sq_ne [Nontrivial k] (c d : I) :
    braidCorrection (k := k) (-1) c d (MvPolynomial.X 0 ^ 2) ≠
      lin k (sanityOuter1 c d 1) + lin k (sanityOuter1 c d 1) := by
  intro same
  rw [braidCorrection_X_zero_sq] at same
  exact dotsAt_first_ne_last c d (lin_injective (add_left_cancel same)).symm

/-! ### Bubbles and the relations of `U` -/

section Relations

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable {C : Matrix I I ℤ} {D : C.RootDatum X Y}
variable {S : D.SymmetrizedForm}

/-- Stacking two diagrams adds their degrees. -/
theorem sanityDegree_comp (wt : X) {x y z : Word I}
    (d : DiagramCategory.mk x ⟶ DiagramCategory.mk y)
    (e : DiagramCategory.mk y ⟶ DiagramCategory.mk z) :
    degree S wt (d ≫ e) = degree S wt d + degree S wt e := by
  unfold degree
  simp only [CategoryTheory.Functor.map_comp]
  exact add_comm _ _

/-- A diagram with one slice has the degree of its generator, at the weight to which the
strands on the left shift `wt`. -/
theorem sanityDegree_slice (wt : X) {x y : Word I} (s : Slice x y) :
    degree S wt s.hom =
      s.gen.degree S (wt + D.wordWeight s.left) := by
  change Multiplicative.toAdd
    (Multiplicative.ofAdd (s.gen.degree S (wt + D.wordWeight s.left)) * 1) = _
  rw [mul_one, toAdd_ofAdd]

/-- The degree of `q` dots on a strand is `q` times that of one dot. -/
theorem degree_dotsAt (wt : X) (x y : Word I) (c : I) (q : ℕ) :
    degree S wt (dotsAt x c y q) =
      q * S.form (D.simpleRoot c) (D.simpleRoot c) := by
  induction q with
  | zero =>
    change degree S wt (𝟙 (DiagramCategory.mk _)) = _
    rw [Nat.cast_zero, zero_mul, degree, CategoryTheory.Functor.map_id]
    rfl
  | succ n ih =>
    refine (sanityDegree_comp wt (dotsAt x c y n) (gAt x (.dot (c, -1)) y)).trans ?_
    rw [ih]
    erw [sanityDegree_slice]
    simp only [Generator.degree]
    push_cast
    ring

/-- The degree of a circle with `q` dots is that of `q - bubbleDots` dots. In particular
`bubbleDots` dots make it zero, which is consistent with the bubble relations and with the
indexing of `bubbleSeries`. -/
theorem degree_bubble_dots (wt : X) (c : I) (o : Bool) (q : ℕ) :
    degree S wt (bubble c o q) =
      ((q - bubbleDots D wt c o : ℤ) : ℚ) *
        S.form (D.simpleRoot c) (D.simpleRoot c) := by
  have pair : S.form wt (D.simpleRoot c) =
      S.form (D.simpleRoot c) (D.simpleRoot c) / 2 *
        D.pairing (D.simpleCoroot c) wt := by
    rw [S.symm, S.form_simpleRoot]
  cases o
  · have lower : degree S wt (Generator.cup c (-1)).hom =
        (Generator.cup c (-1)).degree S (wt + D.wordWeight []) :=
      sanityDegree_slice wt _
    have upper : degree S wt (Generator.cap c (-1)).hom =
        (Generator.cap c (-1)).degree S (wt + D.wordWeight []) :=
      sanityDegree_slice wt _
    refine ((sanityDegree_comp wt
      (Generator.cup c (-1)).hom
      (dotsAt [] c [(c, - -1)] q ≫ (Generator.cap c (-1)).hom)).trans
      (congrArg₂ (· + ·) lower ((sanityDegree_comp wt (dotsAt [] c [(c, - -1)] q)
        (Generator.cap c (-1)).hom).trans
          (congrArg₂ (· + ·) (degree_dotsAt wt _ _ c q) upper)))).trans ?_
    simp [Generator.degree, bubbleDots, Matrix.RootDatum.wordWeight, pair]
    ring
  · have lower : degree S wt (Generator.cup c 1).hom =
        (Generator.cup c 1).degree S (wt + D.wordWeight []) :=
      sanityDegree_slice wt _
    have upper : degree S wt (Generator.cap c 1).hom =
        (Generator.cap c 1).degree S (wt + D.wordWeight []) :=
      sanityDegree_slice wt _
    refine ((sanityDegree_comp wt
      (Generator.cup c 1).hom
      (dotsAt [(c, 1)] c [] q ≫ (Generator.cap c 1).hom)).trans
      (congrArg₂ (· + ·) lower ((sanityDegree_comp wt (dotsAt [(c, 1)] c [] q)
        (Generator.cap c 1).hom).trans
          (congrArg₂ (· + ·) (degree_dotsAt wt _ _ c q) upper)))).trans ?_
    simp [Generator.degree, bubbleDots, Matrix.RootDatum.wordWeight, pair]
    ring

/-- `seriesInverse a` inverts `1 + ∑ a n tⁿ`: every coefficient of positive degree in the product
of the two series vanishes. -/
theorem seriesInverse_mul (a : ℕ → LocalHom k ([] : Word I) []) (m : ℕ) :
    seriesInverse a (m + 1) +
      ∑ s : Fin (m + 1), seriesInverse a s ≫ a (m + 1 - s) = 0 := by
  conv =>
    lhs
    arg 1
    rw [seriesInverse]
  exact neg_add_cancel _

/-- The first two coefficients of the inverse series: one, and the negative of the coefficient of
degree one of the given series. -/
theorem seriesInverse_zero_one (a : ℕ → LocalHom k ([] : Word I) []) :
    seriesInverse a 0 = 𝟙 _ ∧
      seriesInverse a 1 = -a 1 := by
  refine ⟨?_, ?_⟩
  · rw [seriesInverse]
  · rw [seriesInverse, Fin.sum_univ_one]
    simp [seriesInverse]

/-- The first two fake bubbles, those whose number of dots would be negative: the first is one,
and the second is the negative of the first nontrivial bubble of the opposite orientation. -/
theorem bubbleSeries_fake (wt : X) (c : I) (o : Bool)
    (neg : bubbleDots D wt c o + 1 < 0) :
    bubbleSeries (k := k) D wt c o 0 = 𝟙 _ ∧
      bubbleSeries (k := k) D wt c o 1 =
        -lin k (bubble c (!o) (bubbleDots D wt c (!o) + 1).toNat) := by
  simp only [Nat.cast_one, Nat.cast_zero, add_zero, bubbleSeries]
  rw [if_neg (by omega), if_neg (by omega)]
  rw [(seriesInverse_zero_one _).1, (seriesInverse_zero_one _).2]
  simp

/-- The curl relation at a weight with `⟨α_c^∨, wt⟩ = 0`: a cap composed with a crossing below it
equals the negative of the cap of the opposite orientation. -/
theorem curl_weight_zero (wt : X) (c : I)
    (flat : D.pairing (D.simpleCoroot c) wt = 0) :
    CurlRelation (k := k) D wt
      (lin k
          ((gBetween [] (.crossing (c, -1) (c, 1)) [] :
              DiagramCategory.mk [(c, -1), (c, 1)] ⟶
                DiagramCategory.mk [(c, 1), (c, -1)]) ≫
            (gBetween [] (.cap c 1) [] : _ ⟶ DiagramCategory.mk [])) +
        lin k (w := [(c, -1), (c, 1)]) (w' := [])
          (gBetween [] (.cap c (-1)) [] : _ ⟶ DiagramCategory.mk [])) := by
  have unit : bubbleSeries (k := k) D wt c true 0 = 𝟙 _ := by
    simp [seriesInverse, bubbleDots, bubbleSeries, flat]
  have curl := CurlRelation.cap (k := k) (D := D) wt c
  rw [flat] at curl
  simp only [show (0 : ℤ).toNat = 0 from rfl, show (1 : ℤ).toNat = 1 from rfl,
    zero_add, Finset.sum_range_one, unit] at curl
  erw [Category.id_comp, Category.comp_id] at curl
  exact curl

/-- Reflecting a pitchfork trades its scalar for that of the mirror image; over a downward strand
both scalars are trivial. -/
theorem pitchfork_scalars (prm : QParameters S k) (c d : I) (ε : ℤˣ) :
    pitchforkLeft prm c d ε 1 = pitchforkRight prm c d (-ε) 1 ∧
      pitchforkLeft prm c d ε 1 * pitchforkRight prm c d ε 1 = prm.t d c ∧
      pitchforkLeft prm c d ε (-1) = 1 ∧
      pitchforkRight prm c d ε (-1) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [pitchforkLeft, pitchforkRight]

/-- Cyclicity of the dot: turning it by a half turn to the left or to the right gives the same
2-morphism modulo the ideal of the relations. -/
theorem dot_cyclic (prm : QParameters S k) (wt : X) (c : I) :
    InIdeal D (uRelations prm) wt
      (lin k ((gBetween [(c, 1)] (.cup c (-1)) [] :
          DiagramCategory.mk [(c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1), (c, 1)]) ≫
          gAt [(c, 1)] (.dot (c, -1)) [(c, 1)] ≫
        (gBetween [] (.cap c 1) [(c, 1)] :
          DiagramCategory.mk [(c, 1), (c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1)])) -
      lin k ((gBetween [] (.cup c 1) [(c, 1)] :
          DiagramCategory.mk [(c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1), (c, 1)]) ≫
          gAt [(c, 1)] (.dot (c, -1)) [(c, 1)] ≫
        (gBetween [(c, 1)] (.cap c (-1)) [] :
          DiagramCategory.mk [(c, 1), (c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1)]))) := by
  have ofAdj : ∀ {x y : Word I} {e : LocalHom k x y}, AdjunctionRelation prm e →
      InIdeal D (fun M {_ _} q => uRelations prm M q) wt e :=
    fun he => InIdeal.rel (Or.inl he)
  have both := InIdeal.add (ofAdj (AdjunctionRelation.dotCyclic (P := prm) c))
    (InIdeal.smul (-1 : k) (ofAdj (AdjunctionRelation.dotCyclicRight (P := prm) c)))
  rw [neg_one_smul] at both
  convert both using 1
  abel


/-! ### Reading off the coefficient of piece-free diagrams -/

/-- Adding identity strands on either side leaves this coefficient unchanged. -/
theorem flatCoeff_whisker (x y : Word I) (G : Word I → Word I)
    (hG : ∀ z, G z = x ++ z ++ y) {u v : Word I} (e : LocalHom k u v) :
    flatCoeff (Free.mapHom (whisker x y G hG).map e : LocalHom k (G u) (G v)) =
      flatCoeff e := by
  induction e using Finsupp.induction_linear with
  | zero =>
    erw [Free.mapHom_zero]
    simp
  | add e₁ e₂ ih₁ ih₂ => erw [Free.mapHom_add, map_add, map_add, ih₁, ih₂]
  | single d t =>
    erw [Free.mapHom_single, flatCoeff_single,
      flatCoeff_single, pieceCount_whisker]

/-- The coefficient vanishes on a circle, which is built from at least a cup and a cap. -/
theorem flatCoeff_bubble (c : I) (o : Bool) (q : ℕ) :
    flatCoeff (lin k (bubble c o q)) = 0 := by
  have pieces : pieceCount (bubble c o q) ≠ 0 := by
    cases o
    all_goals
      unfold bubble
      erw [pieceCount_comp, pieceCount_hom]
      omega
  rw [flatCoeff_single, if_neg pieces]

/-! ### Membership in the two-sided ideal -/

/-- Draw the strands `l` to the left and `r` to the right of a relation that holds at the weight
just right of `l`: the outcome belongs to the ideal at the weight on the left of `l`. -/
theorem inIdeal_whisker_rel (T : X → ∀ {x y : Word I}, LocalHom k x y → Prop) (wt : X)
    (l r : Word I) {x y : Word I} {e : LocalHom k x y} (he : T (wt + D.wordWeight l) e) :
    InIdeal D T wt (Free.mapHom (DiagramCategory.whiskerRight r).map
      (Free.mapHom (DiagramCategory.whiskerLeft l).map e : LocalHom k (l ++ x) (l ++ y)) :
        LocalHom k (l ++ x ++ r) (l ++ y ++ r)) :=
  InIdeal.whiskerRight r (InIdeal.whiskerLeft l (InIdeal.rel he))

/-- Without any relation, the ideal contains only zero. -/
theorem inIdeal_false (wt : X) {x y : Word I} {e : LocalHom k x y}
    (he : InIdeal D (fun _ {_ _} _ => False) wt e) : e = 0 := by
  induction he with
  | zero => rfl
  | rel absurdity => exact False.elim absurdity
  | smul t _ ih => rw [ih, smul_zero]
  | add _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
  | whiskerLeft l _ ih =>
    subst ih
    exact Free.mapHom_zero _
  | whiskerRight r _ ih =>
    subst ih
    exact Free.mapHom_zero _
  | compLeft d _ ih =>
    subst ih
    exact Limits.comp_zero
  | compRight d _ ih =>
    subst ih
    exact Limits.zero_comp

/-- For a 2-morphism to lie in the ideal it is enough that its underlying combination is a
relation at the far-left weight; the far-right weight plays no role. -/
theorem mem_twoIdeal_of_rel (T : X → ∀ {x y : Word I}, LocalHom k x y → Prop)
    {wt wt' : X} {p q : OneMorphism D wt wt'} {e : TwoMorphism k p q}
    (he : T wt (forgetWeights k p q e)) :
    e ∈ twoIdeal T p q :=
  InIdeal.rel he

/-! ### Weights on which all coroots vanish -/

/-- If all coroots vanish on the weight, then the degree of any circle is positive. -/
theorem degree_bubble_pos (wt : X)
    (flat : ∀ c, D.pairing (D.simpleCoroot c) wt = 0) (c : I) (o : Bool) (q : ℕ) :
    0 < degree S wt (bubble c o q) := by
  obtain ⟨m, hm, norm⟩ := S.exists_form_simpleRoot_self c
  have dots : bubbleDots D wt c o = -1 := by cases o <;> simp [bubbleDots, flat]
  have mpos : (0 : ℚ) < m := by exact_mod_cast hm
  have qnonneg : (0 : ℚ) ≤ q := Nat.cast_nonneg q
  rw [degree_bubble_dots, norm, dots]
  push_cast
  refine mul_pos ?_ ?_
  · linarith
  · positivity

/-- For such a weight, the terms of positive degree in the series of circles have no
piece-free part. -/
theorem flatCoeff_bubbleSeries_succ (wt : X)
    (flat : ∀ c, D.pairing (D.simpleCoroot c) wt = 0) (c : I) (o : Bool) (q : ℕ) :
    flatCoeff (bubbleSeries (k := k) D wt c o (q + 1)) = 0 := by
  have dots : bubbleDots D wt c o = -1 := by
    cases o <;> simp [bubbleDots, flat]
  rw [bubbleSeries]
  rw [if_pos (by omega)]
  exact flatCoeff_bubble _ _ _

/-- For such a weight, the constant term of every element of the ideal of `U` with empty
bottom and top is zero. -/
theorem flatCoeff_eq_zero_of_inIdeal (prm : QParameters S k) {wt : X} {x y : Word I}
    {e : LocalHom k x y} (he : InIdeal D (uRelations prm) wt e) :
    x = [] → y = [] → (∀ c, D.pairing (D.simpleCoroot c) wt = 0) →
      flatCoeff e = 0 := by
  induction he with
  | zero =>
    intros
    exact map_zero _
  | add _ _ ih₁ ih₂ =>
    intro lo up flat
    rw [map_add, ih₁ lo up flat, ih₂ lo up flat, add_zero]
  | smul t _ ih =>
    intro lo up flat
    rw [map_smul, ih lo up flat, smul_zero]
  | rel hrel =>
    intro lo up flat
    rcases hrel with h | h | h | h | h | h | h | h
    · cases h with
      | pitchfork h => cases h <;> simp at lo up
      | _ => simp at lo
    · cases h with
      | neg c o q _ => exact flatCoeff_bubble _ _ _
      | zero c o q hdeg => exact absurd hdeg (degree_bubble_pos _ flat c o q).ne'
    · cases h <;> simp at lo
    · cases h <;> simp at lo up
    · cases h with
      | coeff c q =>
        rw [map_sum]
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [flatCoeff_comp]
        rcases s with _ | s
        · rw [show q + 1 - 0 = q + 1 from rfl, flatCoeff_bubbleSeries_succ _ flat, mul_zero]
        · rw [flatCoeff_bubbleSeries_succ _ flat, zero_mul]
    · cases h <;> simp at lo up
    · cases h <;> simp at lo
    · cases h <;> simp at lo
  | @compLeft M x₀ x₁ x₂ d e _ ih =>
    intro lo up flat
    rw [flatCoeff_comp]
    rw [flatCoeff_single]
    split_ifs with bare
    · have same := eq_of_pieceCount_eq_zero d bare
      rw [ih (same.symm.trans lo) up flat, mul_zero]
    · rw [zero_mul]
  | @compRight M x₀ x₁ x₂ d e _ ih =>
    intro lo up flat
    rw [flatCoeff_comp]
    rw [flatCoeff_single]
    split_ifs with bare
    · have same := eq_of_pieceCount_eq_zero d bare
      rw [ih lo (same.trans up) flat, zero_mul]
    · rw [mul_zero]
  | @whiskerLeft M x₁ x₂ l e _ ih =>
    intro lo up flat
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 lo
    erw [flatCoeff_whisker]
    exact ih rfl (List.append_eq_nil_iff.1 up).2
      (by simpa [Matrix.RootDatum.wordWeight] using flat)
  | @whiskerRight M x₁ x₂ r e _ ih =>
    intro lo up flat
    erw [flatCoeff_whisker]
    exact ih (List.append_eq_nil_iff.1 lo).1 (List.append_eq_nil_iff.1 up).1 flat

/-- The relations do not collapse everything: if all coroots vanish on the weight, the only
multiple of the empty diagram lying in the ideal is zero. -/
theorem eq_zero_of_smul_id_mem (prm : QParameters S k) {wt : X}
    (flat : ∀ c, D.pairing (D.simpleCoroot c) wt = 0) {a : k}
    (mem : InIdeal D (uRelations prm) wt
      (a • lin k (𝟙 (DiagramCategory.mk ([] : Word I))))) :
    a = 0 := by
  have coeff := flatCoeff_eq_zero_of_inIdeal prm mem rfl rfl flat
  rw [map_smul, flatCoeff_single, if_pos (pieceCount_id _)] at coeff
  simpa using coeff

/-- For such a weight no circle, with any number of dots, becomes equal to the empty diagram;
its degree is positive. -/
theorem bubble_sub_id_not_mem [Nontrivial k] (prm : QParameters S k) {wt : X}
    (flat : ∀ c, D.pairing (D.simpleCoroot c) wt = 0) (c : I) (o : Bool) (q : ℕ) :
    ¬ InIdeal D (uRelations prm) wt (lin k (bubble c o q) - lin k (𝟙 _)) := by
  intro mem
  have coeff := flatCoeff_eq_zero_of_inIdeal prm mem rfl rfl flat
  rw [map_sub, flatCoeff_bubble, flatCoeff_single, if_pos (pieceCount_id _)] at coeff
  simp at coeff


/-! ### Which scalars enter the quiver Hecke and mixed relations -/

/-- The factor attached to a crossing is `1` for downward strands, `-1` for two upward strands of
the same colour, and `t c d` for upward strands of distinct colours `c` and `d`. -/
theorem crossingScalar_values (prm : QParameters S k) (c d : I) :
    crossingScalar prm (-1) c d = 1 ∧
      crossingScalar prm 1 c c = -1 ∧
      (c ≠ d → crossingScalar prm 1 c d = prm.t c d) := by
  refine ⟨?_, ?_, fun hcd => ?_⟩
  · rw [crossingScalar, if_neg (by decide)]
  · simp [crossingScalar]
  · simp [crossingScalar, hcd]

/-- Crossing two downward strands twice gives the polynomial `Q c d` evaluated at their dots. -/
theorem quadratic_down (prm : QParameters S k) (c d : I) :
    QuiverHeckeRelation prm (w := [(c, -1), (d, -1)]) (w' := [(c, -1), (d, -1)])
      (lin k ((gBetween [] (.crossing (c, -1) (d, -1)) [] :
          DiagramCategory.mk [(c, -1), (d, -1)] ⟶ DiagramCategory.mk [(d, -1), (c, -1)]) ≫
        (gBetween [] (.crossing (d, -1) (c, -1)) [] :
          _ ⟶ DiagramCategory.mk [(c, -1), (d, -1)])) - polyDots (-1) c d (prm.Q c d)) := by
  have square := QuiverHeckeRelation.quadratic (P := prm) (-1) c d
  simp only [heckeCrossing, (crossingScalar_values prm c d).1,
    (crossingScalar_values prm d c).1, one_smul] at square
  rw [← lin_comp] at square
  exact square

/-- For upward strands of distinct colours, `t c d * t d c` times the double crossing is the
polynomial `Q c d` evaluated at the upward dots. -/
theorem quadratic_up (prm : QParameters S k) {c d : I} (hcd : c ≠ d) :
    QuiverHeckeRelation prm (w := [(c, 1), (d, 1)]) (w' := [(c, 1), (d, 1)])
      ((prm.t c d * prm.t d c) • lin k ((gBetween [] (.crossing (c, 1) (d, 1)) [] :
          DiagramCategory.mk [(c, 1), (d, 1)] ⟶ DiagramCategory.mk [(d, 1), (c, 1)]) ≫
        (gBetween [] (.crossing (d, 1) (c, 1)) [] :
          _ ⟶ DiagramCategory.mk [(c, 1), (d, 1)])) - polyDots 1 c d (prm.Q c d)) := by
  have square := QuiverHeckeRelation.quadratic (P := prm) 1 c d
  simp only [heckeCrossing, (crossingScalar_values prm c d).2.2 hcd,
    (crossingScalar_values prm d c).2.2 hcd.symm] at square
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← lin_comp] at square
  exact square

/-- Sliding a dot through a crossing of two upward strands of the same colour produces the
identity with the sign opposite to the downward case. -/
theorem slideLeft_up (prm : QParameters S k) (c : I) :
    QuiverHeckeRelation prm (w := [(c, 1), (c, 1)]) (w' := [(c, 1), (c, 1)])
      (lin k ((gBetween [] (.dot (c, 1)) [(c, 1)] :
          DiagramCategory.mk [(c, 1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, 1)]) ≫
        (gBetween [] (.crossing (c, 1) (c, 1)) [] :
          _ ⟶ DiagramCategory.mk [(c, 1), (c, 1)])) -
      lin k ((gBetween [] (.crossing (c, 1) (c, 1)) [] :
          DiagramCategory.mk [(c, 1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, 1)]) ≫
        (gBetween [(c, 1)] (.dot (c, 1)) [] :
          _ ⟶ DiagramCategory.mk [(c, 1), (c, 1)])) - lin k (𝟙 _)) := by
  have slide := QuiverHeckeRelation.slideLeft (P := prm) 1 c c
  simp only [heckeCrossing, (crossingScalar_values prm c c).2.1, crossingIdentity,
    dite_true, eqToHom_refl, neg_one_smul] at slide
  rw [Preadditive.neg_comp, Preadditive.comp_neg] at slide
  convert slide using 1
  refine congrArg (· - _) ?_
  rw [lin_comp, lin_comp]
  refine (sub_eq_neg_add _ _).trans ?_
  exact (sub_neg_eq_add _ _).symm

/-- In (2.5) the scalar is the same for the two orders of the strands: its first index is always
the colour of the upward one. -/
theorem mixed_scalars (prm : QParameters S k) {c d : I} (hcd : c ≠ d) :
    MixedRelation prm (w := [(c, 1), (d, -1)]) (w' := [(c, 1), (d, -1)])
        (lin k ((gBetween [] (.crossing (c, 1) (d, -1)) [] :
            DiagramCategory.mk [(c, 1), (d, -1)] ⟶ DiagramCategory.mk [(d, -1), (c, 1)]) ≫
          (gBetween [] (.crossing (d, -1) (c, 1)) [] :
            _ ⟶ DiagramCategory.mk [(c, 1), (d, -1)])) - prm.t c d • lin k (𝟙 _)) ∧
      MixedRelation prm (w := [(d, -1), (c, 1)]) (w' := [(d, -1), (c, 1)])
        (lin k ((gBetween [] (.crossing (d, -1) (c, 1)) [] :
            DiagramCategory.mk [(d, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (d, -1)]) ≫
          (gBetween [] (.crossing (c, 1) (d, -1)) [] :
            _ ⟶ DiagramCategory.mk [(d, -1), (c, 1)])) - prm.t c d • lin k (𝟙 _)) := by
  refine ⟨?_, ?_⟩
  · exact MixedRelation.upLeft c d hcd
  · exact MixedRelation.upRight d c hcd.symm

/-- Pulling a zigzag tight gives the identity strand. -/
theorem zigzag_straight (prm : QParameters S k) (c : I) :
    AdjunctionRelation prm (w := [(c, 1)]) (w' := [(c, 1)])
      (lin k ((gBetween [(c, 1)] (.cup c (-1)) [] :
          DiagramCategory.mk [(c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1), (c, 1)]) ≫
        (gBetween [] (.cap c 1) [(c, 1)] : _ ⟶ DiagramCategory.mk [(c, 1)])) - lin k (𝟙 _)) :=
  AdjunctionRelation.zigzagLeft c 1

/-- When `⟨α_c^∨, wt⟩ = 0`, crossing two opposite strands twice gives minus their identity. -/
theorem doubleCrossing_weight_zero (wt : X) (c : I)
    (flat : D.pairing (D.simpleCoroot c) wt = 0) :
    DoubleCrossingRelation (k := k) D wt (w := [(c, -1), (c, 1)]) (w' := [(c, -1), (c, 1)])
      (lin k (𝟙 _) +
      lin k ((gBetween [] (.crossing (c, -1) (c, 1)) [] :
          DiagramCategory.mk [(c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
        (gBetween [] (.crossing (c, 1) (c, -1)) [] :
          _ ⟶ DiagramCategory.mk [(c, -1), (c, 1)]))) := by
  have twice := DoubleCrossingRelation.doubleLeft (k := k) (D := D) wt c
  rw [flat] at twice
  simpa using twice

/-- Among the relations of `U`: circles of degree zero equal one, and circles of negative degree
vanish. -/
theorem bubble_relations (prm : QParameters S k) (wt : X) (c : I) (o : Bool) (q : ℕ) :
    (degree S wt (bubble c o q) = 0 →
        uRelations prm wt (lin k (bubble c o q) - lin k (𝟙 _))) ∧
      (degree S wt (bubble c o q) < 0 →
        uRelations prm wt (lin k (bubble c o q))) := by
  refine ⟨fun isZero => ?_, fun isNeg => ?_⟩
  · exact Or.inr (Or.inl (.zero wt c o q isZero))
  · exact Or.inr (Or.inl (.neg wt c o q isNeg))

/-- Each family of displayed relations is contained in the displayed relations, and these in turn
are contained in the relations of `U`. -/
theorem figureRelations_le (prm : QParameters S k) (wt : X) {x y : Word I}
    (ρ : LocalHom k x y) :
    (PitchforkRelation prm ρ → FigureRelations prm wt ρ) ∧
      (InversionRelation D wt ρ → FigureRelations prm wt ρ) ∧
      (CurlRelation D wt ρ → FigureRelations prm wt ρ) ∧
      (DoubleCrossingRelation D wt ρ → FigureRelations prm wt ρ) ∧
      (MixedRelation prm ρ → FigureRelations prm wt ρ) ∧
      (FigureRelations prm wt ρ → uRelations prm wt ρ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro mem
  · exact Or.inl mem
  · exact Or.inr (Or.inl mem)
  · exact Or.inr (Or.inr (Or.inl mem))
  · exact Or.inr (Or.inr (Or.inr (Or.inl mem)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr mem)))
  · exact Or.inr (Or.inr (Or.inr mem))

/-- The empty diagram at the weight zero is not among the relations of `U`, so it is not set to
zero by any of them. -/
theorem one_not_uRelations [Nontrivial k] (prm : QParameters S k) :
    ¬ uRelations prm (0 : X) (lin k (𝟙 (DiagramCategory.mk ([] : Word I)))) := by
  intro mem
  have flat : ∀ c, D.pairing (D.simpleCoroot c) (0 : X) = 0 := fun c => map_zero _
  have scaled : InIdeal D (uRelations prm) (0 : X)
      ((1 : k) • lin k (𝟙 (DiagramCategory.mk ([] : Word I)))) := by
    rw [one_smul]
    exact InIdeal.rel mem
  exact absurd (eq_zero_of_smul_id_mem prm flat scaled) one_ne_zero

/-- In particular the empty diagram is not among the displayed relations. -/
theorem one_not_figureRelations [Nontrivial k] (prm : QParameters S k) :
    ¬ FigureRelations prm (0 : X) (lin k (𝟙 (DiagramCategory.mk ([] : Word I)))) := by
  intro displayed
  exact one_not_uRelations prm ((figureRelations_le prm 0 _).2.2.2.2.2 displayed)


/-! ### Objects, morphisms and equalities in `U` -/

/-- The 2-morphism of the free two-category given by a single diagram. -/
def sanityTwo (R : Type*) [CommRing R] {lo hi : X} {f g : OneMorphism D lo hi}
    (diag : DiagramCategory.mk f.1 ⟶ DiagramCategory.mk g.1) :
    TwoMorphism R f g :=
  Finsupp.single (InducedCategory.homMk diag) 1

/-- Forgetting the weights of this 2-morphism gives the diagram back. -/
theorem forgetWeights_sanityTwo {lo hi : X} {p q : OneMorphism D lo hi}
    (diag : DiagramCategory.mk p.1 ⟶ DiagramCategory.mk q.1) :
    forgetWeights k p q (sanityTwo k diag) = lin k diag := by
  exact Finsupp.mapDomain_single

/-- An object of `U` is a weight. -/
theorem u_objects (prm : QParameters S k) : (U prm).α = X := rfl

/-- A 1-morphism of `U` has an underlying word; composites concatenate the words, and identities
have the empty one. -/
theorem u_oneMorphisms (prm : QParameters S k) {p q r : UObj prm}
    (F : p ⟶ q) (G : q ⟶ r) :
    (F ≫ G).as.1 = F.as.1 ++ G.as.1 ∧ (𝟙 p : p ⟶ p).as.1 = [] :=
  And.intro rfl rfl

/-- Equality in `U` of two 2-morphisms of the free two-category means that their difference
belongs to the ideal generated by the relations. -/
theorem u_map_eq_iff (prm : QParameters S k) {lo hi : X}
    {F G : HomCategory D k lo hi} (η θ : F ⟶ G) :
    (UHomCategory.functor prm lo hi).map η = (UHomCategory.functor prm lo hi).map θ ↔
      η - θ ∈ twoIdeal (uRelations prm) F G := by
  exact CategoryTheory.Quotient.functor_map_eq_iff (uHomRel prm lo hi) η θ

/-- In `U` every circle of degree zero equals the identity. -/
theorem u_bubble_eq_id (prm : QParameters S k) (wt : X) (c : I) (o : Bool) (q : ℕ)
    (isZero : degree S wt (bubble c o q) = 0) :
    (UHomCategory.functor prm wt wt).map
        (Finsupp.single (InducedCategory.homMk (bubble c o q) :
          (show BlankHomCategory D wt wt from OneMorphism.id wt) ⟶ OneMorphism.id wt) (1 : k) :
            TwoMorphism k (OneMorphism.id wt) (OneMorphism.id (D := D) wt)) =
      (UHomCategory.functor prm wt wt).map (𝟙 _) := by
  have forget_eq : forgetWeights k (OneMorphism.id wt) (OneMorphism.id (D := D) wt)
      (sanityTwo k (bubble c o q) - sanityTwo k (𝟙 _)) =
        lin k (bubble c o q) - lin k (𝟙 _) := by
    exact (map_sub _ _ _).trans <| congrArg₂ (fun s t => s - t)
      (forgetWeights_sanityTwo _) (forgetWeights_sanityTwo _)
  refine (u_map_eq_iff prm _ _).mpr (InIdeal.rel ?_)
  exact forget_eq ▸ (bubble_relations prm wt c o q).1 isZero

/-- In `U` the zigzag on `Eᵢ` equals the identity of `Eᵢ`. -/
theorem u_zigzag (prm : QParameters S k) (wt : X) (c : I) :
    (UHomCategory.functor prm wt (wt + D.simpleRoot c)).map
        (sanityTwo k (f := OneMorphism.E c wt) (g := OneMorphism.E (D := D) c wt)
          ((gBetween [(c, 1)] (.cup c (-1)) [] :
            DiagramCategory.mk [(c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1), (c, 1)]) ≫
          (gBetween [] (.cap c 1) [(c, 1)] : _ ⟶ DiagramCategory.mk [(c, 1)]))) =
      (UHomCategory.functor prm wt (wt + D.simpleRoot c)).map (𝟙 _) := by
  have forget_eq : forgetWeights k (OneMorphism.E c wt) (OneMorphism.E (D := D) c wt)
      (sanityTwo k ((gBetween [(c, 1)] (.cup c (-1)) [] :
            DiagramCategory.mk [(c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1), (c, 1)]) ≫
          (gBetween [] (.cap c 1) [(c, 1)] : _ ⟶ DiagramCategory.mk [(c, 1)])) -
        sanityTwo k (𝟙 _)) =
      lin k ((gBetween [(c, 1)] (.cup c (-1)) [] :
            DiagramCategory.mk [(c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1), (c, 1)]) ≫
          (gBetween [] (.cap c 1) [(c, 1)] : _ ⟶ DiagramCategory.mk [(c, 1)])) - lin k (𝟙 _) := by
    exact (map_sub _ _ _).trans <| congrArg₂ (fun s t => s - t)
      (forgetWeights_sanityTwo _) (forgetWeights_sanityTwo _)
  refine (u_map_eq_iff prm _ _).mpr (InIdeal.rel ?_)
  exact forget_eq ▸ Or.inl (zigzag_straight prm c)

/-- Nontriviality of `U`: if every coroot vanishes on the weight, distinct scalars give distinct
multiples of the identity 2-morphism of the identity 1-morphism. -/
theorem u_scalar_faithful (prm : QParameters S k) (wt : X)
    (flat : ∀ c, D.pairing (D.simpleCoroot c) wt = 0) {a b : k}
    (same : (UHomCategory.functor prm wt wt).map
        (a • 𝟙 (show HomCategory D k wt wt from OneMorphism.id wt)) =
      (UHomCategory.functor prm wt wt).map
        (b • 𝟙 (show HomCategory D k wt wt from OneMorphism.id wt))) :
    a = b := by
  have mem : InIdeal D (uRelations prm) wt
      (forgetWeights k (OneMorphism.id wt) (OneMorphism.id wt)
        (a • sanityTwo k (𝟙 _) - b • sanityTwo k (𝟙 _))) :=
    (u_map_eq_iff prm _ _).mp same
  rw [map_sub, map_smul, map_smul, forgetWeights_sanityTwo, ← sub_smul] at mem
  have diff : a - b = 0 := eq_zero_of_smul_id_mem prm flat mem
  exact sub_eq_zero.1 diff

/-- Whiskering on the left by a 1-morphism of `U` is a linear operation on 2-morphisms. -/
theorem u_whiskerLeft_linear (prm : QParameters S k) {p q r : UObj prm}
    (F : p ⟶ q) {G H : q ⟶ r} (a : k) (σ τ : G ⟶ H) :
    Bicategory.whiskerLeft F (a • σ + τ) =
      a • Bicategory.whiskerLeft F σ + Bicategory.whiskerLeft F τ := by
  rw [BicategoryLinear.whiskerLeft_add (k := k)]
  rw [BicategoryLinear.whiskerLeft_smul]

/-! ### Homogeneity of the relations -/

/-- The submodule spanned by the diagrams whose degree is `deg` when the far-left region
has weight `wt`. -/
def sanityHom (frm : D.SymmetrizedForm) (wt : X) (deg : ℚ) (x y : Word I) :
    Submodule k (LocalHom k x y) :=
  Finsupp.supported k k {d | degree frm wt d = deg}

/-- A single diagram of degree `deg` lies in that submodule. -/
theorem lin_mem_sanityHom {wt : X} {deg : ℚ} {x y : Word I}
    {d : DiagramCategory.mk x ⟶ DiagramCategory.mk y} (hdeg : degree S wt d = deg) :
    lin k d ∈ sanityHom S wt deg x y := by
  exact Finsupp.single_mem_supported k 1 hdeg

/-- The composite of homogeneous combinations is homogeneous, of the sum of the
degrees. -/
theorem comp_mem_sanityHom {wt : X} {m n : ℚ} {x y z : Word I}
    {p : LocalHom k x y} {q : LocalHom k y z}
    (hp : p ∈ sanityHom S wt m x y) (hq : q ∈ sanityHom S wt n y z) :
    p ≫ q ∈ sanityHom S wt (m + n) x z := by
  rw [localHom_eq_sum_lin p, localHom_eq_sum_lin q, Preadditive.sum_comp]
  refine sum_mem fun d hd => ?_
  have degd : degree S wt d = m := hp hd
  rw [Preadditive.comp_sum]
  refine sum_mem fun e he => ?_
  have dege : degree S wt e = n := hq he
  rw [Linear.smul_comp, Linear.comp_smul]
  rw [← lin_comp]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (lin_mem_sanityHom ?_))
  exact (sanityDegree_comp wt d e).trans (congrArg₂ (· + ·) degd dege)

/-- A variant in which the total degree is prescribed. -/
theorem comp_mem_sanityHom' {wt : X} {m n t : ℚ} {x y z : Word I}
    {p : LocalHom k x y} {q : LocalHom k y z}
    (hp : p ∈ sanityHom S wt m x y) (hq : q ∈ sanityHom S wt n y z)
    (total : m + n = t) : p ≫ q ∈ sanityHom S wt t x z := by
  subst total
  exact comp_mem_sanityHom hp hq

/-- Identity diagrams have degree zero. -/
theorem sanityDegree_id (wt : X) (x : Word I) :
    degree S wt (𝟙 (DiagramCategory.mk x)) = 0 := by
  rw [degree]
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- A generator placed between two words has the degree of the generator at the weight
to its left. -/
theorem sanityDegree_gBetween (wt : X) {x y : Word I}
    (l : Word I) (γ : Generator I) (r : Word I)
    (lo : l ++ γ.bottom ++ r = x) (up : l ++ γ.top ++ r = y) :
    degree S wt (gBetween l γ r lo up) = γ.degree S (wt + D.wordWeight l) := by
  exact sanityDegree_slice wt _

/-- For two generators stacked vertically the degree is the sum of the two degrees. -/
theorem sanityDegree_two (wt : X) {x y z : Word I}
    (l₁ l₂ : Word I) (γ₁ γ₂ : Generator I) (r₁ r₂ : Word I)
    (lo₁ : l₁ ++ γ₁.bottom ++ r₁ = x) (up₁ : l₁ ++ γ₁.top ++ r₁ = y)
    (lo₂ : l₂ ++ γ₂.bottom ++ r₂ = y) (up₂ : l₂ ++ γ₂.top ++ r₂ = z) :
    degree S wt (gBetween l₁ γ₁ r₁ lo₁ up₁ ≫ gBetween l₂ γ₂ r₂ lo₂ up₂) =
      γ₁.degree S (wt + D.wordWeight l₁) + γ₂.degree S (wt + D.wordWeight l₂) := by
  refine (sanityDegree_comp wt _ _).trans ?_
  exact congrArg₂ (· + ·) (sanityDegree_gBetween wt l₁ γ₁ r₁ lo₁ up₁)
    (sanityDegree_gBetween wt l₂ γ₂ r₂ lo₂ up₂)

/-- The degree of a strand, upward or downward, that carries `q` dots. -/
theorem sanityDegree_dotsOn (wt : X) (l : Word I) (s : I × ℤˣ) (r : Word I) (q : ℕ) :
    degree S wt (dotsOn l s r q) =
      q * S.form (D.simpleRoot s.1) (D.simpleRoot s.1) := by
  induction q with
  | zero =>
    refine (sanityDegree_id wt _).trans ?_
    simp
  | succ m ih =>
    refine (sanityDegree_comp wt (dotsOn l s r m) (gAt l (.dot s) r)).trans ?_
    rw [ih]
    erw [sanityDegree_slice]
    simp only [Generator.degree]
    push_cast
    ring

/-- The form on a weight and a simple root, in terms of the coroot. -/
theorem sanityForm_root (wt : X) (c : I) :
    S.form wt (D.simpleRoot c) =
      S.form (D.simpleRoot c) (D.simpleRoot c) / 2 * D.pairing (D.simpleCoroot c) wt := by
  rw [S.symm]
  rw [S.form_simpleRoot]

/-- If the term of index `m` of a series has degree `m * step`, then so does the term of
index `m` of its inverse. -/
theorem seriesInverse_mem_sanityHom {wt : X} {step : ℚ}
    (ser : ℕ → LocalHom k ([] : Word I) [])
    (hser : ∀ m : ℕ, 0 < m → ser m ∈ sanityHom S wt (m * step) [] []) (a : ℕ) :
    seriesInverse ser a ∈ sanityHom S wt (a * step) [] [] := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    cases a with
    | zero =>
      rw [seriesInverse]
      refine lin_mem_sanityHom ((sanityDegree_id wt _).trans ?_)
      simp
    | succ m =>
      rw [seriesInverse]
      refine neg_mem (sum_mem fun j _ => ?_)
      refine comp_mem_sanityHom' (ih j j.isLt) (hser _ (by omega)) ?_
      rw [Nat.cast_sub j.isLt.le]
      ring

/-- In a series of circles, whether genuine or fake, the term of index `q` is homogeneous of
degree `q` times the degree of a dot. -/
theorem bubbleSeries_mem_sanityHom (wt : X) (c : I) (o : Bool) (q : ℕ) :
    bubbleSeries (k := k) D wt c o q ∈
      sanityHom S wt (q * S.form (D.simpleRoot c) (D.simpleRoot c)) [] [] := by
  rw [bubbleSeries]
  split_ifs with genuine
  · refine lin_mem_sanityHom ?_
    refine (degree_bubble_dots wt c o _).trans ?_
    rw [Int.toNat_of_nonneg genuine]
    simp
  · refine seriesInverse_mem_sanityHom _ (fun m hm => lin_mem_sanityHom ?_) q
    refine (degree_bubble_dots wt c (!o) _).trans ?_
    rw [Int.toNat_of_nonneg (by cases o <;> simp [bubbleDots] at genuine ⊢ <;> omega)]
    simp

/-- The identity term in the relations sliding a dot through a crossing is homogeneous of
the expected degree. -/
theorem crossingIdentity_mem_sanityHom (wt : X) (sgn : ℤˣ) (c d : I) :
    crossingIdentity (k := k) sgn c d ∈ sanityHom S wt
      (S.form (D.simpleRoot c) (D.simpleRoot c) - S.form (D.simpleRoot c) (D.simpleRoot d))
      [(c, sgn), (d, sgn)] [(d, sgn), (c, sgn)] := by
  rw [crossingIdentity]
  split_ifs with hcd
  · subst hcd
    refine lin_mem_sanityHom ?_
    exact (sanityDegree_id wt _).trans (sub_self _).symm
  · exact zero_mem _

/-- The rescaled crossing of the quiver Hecke relations is homogeneous, of degree minus
the form of the two roots. -/
theorem heckeCrossing_mem_sanityHom (prm : QParameters S k) (wt : X) (sgn : ℤˣ)
    (l : Word I) (c d : I) (r : Word I) {x y : Word I}
    (lo : l ++ [(c, sgn), (d, sgn)] ++ r = x)
    (up : l ++ [(d, sgn), (c, sgn)] ++ r = y) :
    heckeCrossing prm sgn l c d r lo up ∈
      sanityHom S wt (-S.form (D.simpleRoot c) (D.simpleRoot d)) x y := by
  refine Submodule.smul_mem _ _ (lin_mem_sanityHom ?_)
  refine (sanityDegree_gBetween wt _ _ _ _ _).trans ?_
  simp [Generator.degree]

/-- Every quiver Hecke relation is homogeneous: all its terms share one degree. -/
theorem quiverHeckeRelation_homogeneous (prm : QParameters S k) (wt : X)
    {x y : Word I} {ρ : LocalHom k x y} (rel : QuiverHeckeRelation prm ρ) :
    ∃ deg, ρ ∈ sanityHom S wt deg x y := by
  cases rel with
  | slideLeft sgn c d =>
    refine ⟨_, sub_mem (sub_mem ?_ ?_) (crossingIdentity_mem_sanityHom wt sgn c d)⟩
    · refine comp_mem_sanityHom' (heckeCrossing_mem_sanityHom prm wt ..)
        (lin_mem_sanityHom (sanityDegree_slice wt _)) ?_
      simp [Generator.degree]
      ring
    · refine comp_mem_sanityHom' (lin_mem_sanityHom (sanityDegree_slice wt _))
        (heckeCrossing_mem_sanityHom prm wt ..) ?_
      simp [Generator.degree]
      ring
  | slideRight sgn c d =>
    -- the identity term only occurs for equal labels, where both dots have the same degree
    have resolve : crossingIdentity (k := k) sgn c d ∈ sanityHom S wt
        (S.form (D.simpleRoot d) (D.simpleRoot d) - S.form (D.simpleRoot c) (D.simpleRoot d))
        [(c, sgn), (d, sgn)] [(d, sgn), (c, sgn)] := by
      by_cases same : c = d
      · subst same
        exact crossingIdentity_mem_sanityHom wt sgn _ _
      · rw [crossingIdentity, dif_neg same]
        exact zero_mem _
    refine ⟨_, add_mem (sub_mem ?_ ?_) resolve⟩
    · refine comp_mem_sanityHom' (heckeCrossing_mem_sanityHom prm wt ..)
        (lin_mem_sanityHom (sanityDegree_slice wt _)) ?_
      simp [Generator.degree]
      ring
    · refine comp_mem_sanityHom' (lin_mem_sanityHom (sanityDegree_slice wt _))
        (heckeCrossing_mem_sanityHom prm wt ..) ?_
      simp [Generator.degree]
      ring
  | quadratic sgn c d =>
    have flipped := S.symm (D.simpleRoot d) (D.simpleRoot c)
    refine ⟨-(2 * S.form (D.simpleRoot c) (D.simpleRoot d)), sub_mem ?_ (sum_mem fun e he => ?_)⟩
    · refine comp_mem_sanityHom' (heckeCrossing_mem_sanityHom prm wt ..)
        (heckeCrossing_mem_sanityHom prm wt ..) ?_
      rw [flipped]
      ring
    · refine Submodule.smul_mem _ _ (lin_mem_sanityHom ?_)
      refine Eq.trans (sanityDegree_comp wt _ _) ?_
      iterate 2 erw [sanityDegree_dotsOn]
      linarith [prm.isHomogeneous c d e he]
  | braid sgn b c d _ =>
    refine ⟨-(S.form (D.simpleRoot b) (D.simpleRoot c) + S.form (D.simpleRoot b) (D.simpleRoot d)
      + S.form (D.simpleRoot c) (D.simpleRoot d)), sub_mem ?_ ?_⟩
    all_goals
      refine comp_mem_sanityHom' (heckeCrossing_mem_sanityHom prm wt ..)
        (comp_mem_sanityHom (heckeCrossing_mem_sanityHom prm wt ..)
          (heckeCrossing_mem_sanityHom prm wt ..)) ?_
      ring
  | braidCorr sgn c d _ =>
    have flipped := S.symm (D.simpleRoot d) (D.simpleRoot c)
    refine ⟨-(2 * S.form (D.simpleRoot c) (D.simpleRoot d)
      + S.form (D.simpleRoot c) (D.simpleRoot c)), sub_mem (sub_mem ?_ ?_) ?_⟩
    iterate 2
      · refine comp_mem_sanityHom' (heckeCrossing_mem_sanityHom prm wt ..)
          (comp_mem_sanityHom (heckeCrossing_mem_sanityHom prm wt ..)
            (heckeCrossing_mem_sanityHom prm wt ..)) ?_
        rw [flipped]
        ring
    · refine sum_mem fun e he => sum_mem fun m hm => ?_
      refine Submodule.smul_mem _ _ (lin_mem_sanityHom ?_)
      refine Eq.trans (sanityDegree_comp wt _ _) ?_
      erw [sanityDegree_comp]
      iterate 3 erw [sanityDegree_dotsOn]
      have below := Finset.mem_range.1 hm
      have small : m ≤ e 0 - 1 := by omega
      have pos : 1 ≤ e 0 := by omega
      rw [Nat.cast_sub small, Nat.cast_sub pos]
      push_cast
      linarith [prm.isHomogeneous c d e he]

/-- The two sides of a pitchfork relation agree in degree. -/
theorem pitchforkRelation_homogeneous (prm : QParameters S k) (wt : X)
    {x y : Word I} {ρ : LocalHom k x y} (rel : PitchforkRelation prm ρ) :
    ∃ deg, ρ ∈ sanityHom S wt deg x y := by
  cases rel with
  | cap c d sgn ε | cup c d sgn ε =>
    have flipped := S.symm (D.simpleRoot d) (D.simpleRoot c)
    refine ⟨_, sub_mem (Submodule.smul_mem _ _ <| lin_mem_sanityHom rfl)
      (Submodule.smul_mem _ _ <| lin_mem_sanityHom ?_)⟩
    refine (sanityDegree_two wt ..).trans ?_
    refine Eq.trans ?_ (sanityDegree_two wt ..).symm
    obtain rfl | rfl := Int.units_eq_one_or ε <;>
      obtain rfl | rfl := Int.units_eq_one_or sgn <;>
      simp [Matrix.RootDatum.signedRoot, Matrix.RootDatum.wordWeight, Generator.degree,
        flipped] <;>
      ring

/-- The relations that make the generating 1-morphisms biadjoint are homogeneous. -/
theorem adjunctionRelation_homogeneous (prm : QParameters S k) (wt : X)
    {x y : Word I} {ρ : LocalHom k x y} (rel : AdjunctionRelation prm ρ) :
    ∃ deg, ρ ∈ sanityHom S wt deg x y := by
  cases rel with
  | pitchfork fork => exact pitchforkRelation_homogeneous prm wt fork
  | zigzagLeft c sgn | zigzagRight c sgn =>
    refine ⟨0, sub_mem (lin_mem_sanityHom ?_) (lin_mem_sanityHom ?_)⟩
    · refine (sanityDegree_two wt ..).trans ?_
      obtain rfl | rfl := Int.units_eq_one_or sgn <;>
        simp [Matrix.RootDatum.signedRoot, Matrix.RootDatum.wordWeight, Generator.degree] <;>
        ring
    · exact sanityDegree_id wt _
  | dotCyclic c | dotCyclicRight c =>
    refine ⟨_, sub_mem (lin_mem_sanityHom ?_)
      (lin_mem_sanityHom (sanityDegree_gBetween wt ..))⟩
    refine ((sanityDegree_comp wt _ _).trans <| congrArg₂ (· + ·)
      (sanityDegree_gBetween wt ..) <| (sanityDegree_comp wt _ _).trans <|
        congrArg₂ (· + ·) (sanityDegree_slice wt _) (sanityDegree_gBetween wt ..)).trans ?_
    simp [Matrix.RootDatum.signedRoot, Matrix.RootDatum.wordWeight, Generator.degree]
    ring

/-- A curl has the same degree as each term of its resolution. -/
theorem curlRelation_homogeneous (wt : X) {x y : Word I}
    {ρ : LocalHom k x y} (rel : CurlRelation D wt ρ) :
    ∃ deg, ρ ∈ sanityHom S wt deg x y := by
  cases rel with
  | cap c =>
    refine ⟨S.form (D.simpleRoot c) (D.simpleRoot c) / 2
      * (D.pairing (D.simpleCoroot c) wt + 1), ?_⟩
    refine add_mem (lin_mem_sanityHom ?_) (sum_mem fun m hm => ?_)
    · refine (sanityDegree_two wt ..).trans ?_
      simp [sanityForm_root wt c, Generator.degree, Matrix.RootDatum.wordWeight]
      ring
    · have below := Finset.mem_range.1 hm
      have dots : (((D.pairing (D.simpleCoroot c) wt).toNat - m : ℕ) : ℚ) =
          D.pairing (D.simpleCoroot c) wt - m := by
        have dotsInt : (((D.pairing (D.simpleCoroot c) wt).toNat - m : ℕ) : ℤ) =
            D.pairing (D.simpleCoroot c) wt - m := by omega
        exact_mod_cast dotsInt
      refine comp_mem_sanityHom' (lin_mem_sanityHom rfl)
        (bubbleSeries_mem_sanityHom wt c true m) ?_
      erw [sanityDegree_comp, degree_dotsAt]
      erw [sanityDegree_gBetween, dots]
      simp [sanityForm_root wt c, Generator.degree, Matrix.RootDatum.wordWeight]
      ring
  | cup c =>
    refine ⟨S.form (D.simpleRoot c) (D.simpleRoot c) / 2
      * (1 - D.pairing (D.simpleCoroot c) wt), ?_⟩
    refine sub_mem (lin_mem_sanityHom ?_) (sum_mem fun m hm => ?_)
    · refine (sanityDegree_two wt ..).trans ?_
      simp [sanityForm_root wt c, Generator.degree, Matrix.RootDatum.wordWeight]
      ring
    · have below := Finset.mem_range.1 hm
      have dots : (((-D.pairing (D.simpleCoroot c) wt).toNat - m : ℕ) : ℚ) =
          -D.pairing (D.simpleCoroot c) wt - m := by
        have dotsInt : (((-D.pairing (D.simpleCoroot c) wt).toNat - m : ℕ) : ℤ) =
            -D.pairing (D.simpleCoroot c) wt - m := by omega
        exact_mod_cast dotsInt
      refine comp_mem_sanityHom' (bubbleSeries_mem_sanityHom wt c false m)
        (lin_mem_sanityHom rfl) ?_
      erw [sanityDegree_comp, sanityDegree_gBetween]
      erw [degree_dotsAt, dots]
      simp [sanityForm_root wt c, Generator.degree, Matrix.RootDatum.wordWeight]
      ring

/-- The double-crossing relations are homogeneous of degree zero. -/
theorem doubleCrossingRelation_homogeneous (wt : X) {x y : Word I}
    {ρ : LocalHom k x y} (rel : DoubleCrossingRelation D wt ρ) :
    ρ ∈ sanityHom S wt 0 x y := by
  cases rel with
  | doubleLeft c =>
    refine sub_mem (add_mem (lin_mem_sanityHom (sanityDegree_id wt _)) ?_) ?_
    · refine lin_mem_sanityHom ?_
      refine (sanityDegree_two wt ..).trans ?_
      simp [Generator.degree]
    · refine sum_mem fun m hm => sum_mem fun n hn => ?_
      have belowM := Finset.mem_range.1 hm
      have belowN := Finset.mem_range.1 hn
      have dots : (((D.pairing (D.simpleCoroot c) wt).toNat - 1 - m - n : ℕ) : ℚ) =
          D.pairing (D.simpleCoroot c) wt - 1 - m - n := by
        have dotsInt : (((D.pairing (D.simpleCoroot c) wt).toNat - 1 - m - n : ℕ) : ℤ) =
            D.pairing (D.simpleCoroot c) wt - 1 - m - n := by omega
        exact_mod_cast dotsInt
      refine comp_mem_sanityHom' (lin_mem_sanityHom rfl) (comp_mem_sanityHom
        (bubbleSeries_mem_sanityHom wt c true n) (lin_mem_sanityHom rfl)) ?_
      erw [sanityDegree_comp, sanityDegree_comp]
      erw [degree_dotsAt, degree_dotsAt, sanityDegree_gBetween, dots]
      simp [sanityForm_root wt c, Generator.degree, Matrix.RootDatum.wordWeight]
      ring
  | doubleRight c =>
    refine sub_mem (add_mem (lin_mem_sanityHom (sanityDegree_id wt _)) ?_) ?_
    · refine lin_mem_sanityHom ?_
      refine (sanityDegree_two wt ..).trans ?_
      simp [Generator.degree]
    · refine sum_mem fun m hm => sum_mem fun n hn => ?_
      have belowM := Finset.mem_range.1 hm
      have belowN := Finset.mem_range.1 hn
      have dots : (((-D.pairing (D.simpleCoroot c) wt).toNat - 1 - m - n : ℕ) : ℚ) =
          -D.pairing (D.simpleCoroot c) wt - 1 - m - n := by
        have dotsInt : (((-D.pairing (D.simpleCoroot c) wt).toNat - 1 - m - n : ℕ) : ℤ) =
            -D.pairing (D.simpleCoroot c) wt - 1 - m - n := by omega
        exact_mod_cast dotsInt
      refine comp_mem_sanityHom' (lin_mem_sanityHom rfl) (comp_mem_sanityHom
        (bubbleSeries_mem_sanityHom wt c false n) (lin_mem_sanityHom rfl)) ?_
      erw [sanityDegree_comp, sanityDegree_comp]
      erw [degree_dotsAt, degree_dotsAt, sanityDegree_gBetween, dots]
      simp [sanityForm_root wt c, Generator.degree, Matrix.RootDatum.wordWeight]
      ring

/-- The displayed relations (2.2) to (2.5) are homogeneous, which is a check on the numbers of
dots that appear in them. -/
theorem figureRelations_homogeneous (prm : QParameters S k) (wt : X)
    {x y : Word I} {ρ : LocalHom k x y} (rel : FigureRelations prm wt ρ) :
    ∃ deg, ρ ∈ sanityHom S wt deg x y := by
  obtain fork | inversion | curl | double | mixed := rel
  · exact pitchforkRelation_homogeneous prm wt fork
  · cases inversion with
    | coeff c m =>
      refine ⟨((m + 1 : ℕ) : ℚ) * S.form (D.simpleRoot c) (D.simpleRoot c), ?_⟩
      refine sum_mem fun j hj => ?_
      refine comp_mem_sanityHom' (bubbleSeries_mem_sanityHom wt c true j)
        (bubbleSeries_mem_sanityHom wt c false _) ?_
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
      ring
  · exact curlRelation_homogeneous wt curl
  · exact ⟨0, doubleCrossingRelation_homogeneous wt double⟩
  · cases mixed
    all_goals
      refine ⟨0, sub_mem (lin_mem_sanityHom ?_) (Submodule.smul_mem _ _ ?_)⟩
      · refine (sanityDegree_two wt ..).trans ?_
        simp [Generator.degree]
      · exact lin_mem_sanityHom (sanityDegree_id wt _)

/-- Every defining relation of `U` is homogeneous, so that `U` is graded by the degree of
diagrams. -/
theorem uRelations_homogeneous (prm : QParameters S k) (wt : X)
    {x y : Word I} {ρ : LocalHom k x y} (rel : uRelations prm wt ρ) :
    ∃ deg, ρ ∈ sanityHom S wt deg x y := by
  obtain adj | circle | hecke | figure := rel
  · exact adjunctionRelation_homogeneous prm wt adj
  · cases circle with
    | neg c o q _ => exact ⟨degree S wt (bubble c o q), lin_mem_sanityHom rfl⟩
    | zero c o q flat =>
      exact ⟨0, sub_mem (lin_mem_sanityHom flat) (lin_mem_sanityHom (sanityDegree_id wt _))⟩
  · exact quiverHeckeRelation_homogeneous prm wt hecke
  · exact figureRelations_homogeneous prm wt figure


/-! ### What the relations say at special weights -/

/-- Among the relations on single bubbles are all circles of negative degree, and, for each circle
of degree zero, its difference with the empty diagram. -/
theorem bubbleRelation_cases (wt : X) (c : I) (o : Bool) (q : ℕ) :
    (degree S wt (bubble c o q) < 0 →
        BubbleRelation (k := k) S wt (lin k (bubble c o q))) ∧
      (degree S wt (bubble c o q) = 0 →
        BubbleRelation (k := k) S wt (lin k (bubble c o q) - lin k (𝟙 _))) :=
  ⟨fun below => BubbleRelation.neg wt c o q below,
    fun flat => BubbleRelation.zero wt c o q flat⟩

/-- A term of the series of circles is a genuine bubble as soon as its prescribed number of dots
is nonnegative. -/
theorem bubbleSeries_of_nonneg (wt : X) (c : I) (o : Bool) (q : ℕ)
    (genuine : 0 ≤ bubbleDots D wt c o + q) :
    bubbleSeries (k := k) D wt c o q =
      lin k (bubble c o (bubbleDots D wt c o + q).toNat) := by
  rw [bubbleSeries]
  exact if_pos genuine

/-- At a weight on which the coroot of `c` vanishes, the first inversion relation says that the
two circles without dots add up to zero. -/
theorem inversion_weight_zero (wt : X) (c : I)
    (flat : D.pairing (D.simpleCoroot c) wt = 0) :
    InversionRelation (k := k) D wt
      (lin k (bubble c false 0) + lin k (bubble c true 0)) := by
  have lowest := InversionRelation.coeff (k := k) (D := D) wt c 0
  simp only [bubbleSeries, bubbleDots, flat, zero_add, zero_sub, neg_zero,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.sub_zero, Nat.sub_self] at lowest
  simp [seriesInverse] at lowest
  exact lowest

/-- If both strands at the bottom left point up, then the scalar `t e c` occurs on that side of the
pitchfork relation and not on the other. -/
theorem pitchfork_upward (prm : QParameters S k) (c e : I) :
    PitchforkRelation prm
      (w := [(c, 1), (e, 1), (c, -1)])
      (w' := [(e, 1)])
      (prm.t e c • lin k (
          (gBetween [] (.crossing (c, 1) (e, 1)) [(c, -1)] : DiagramCategory.mk
            [(c, 1), (e, 1), (c, -1)] ⟶ DiagramCategory.mk [(e, 1), (c, 1), (c, -1)]) ≫
          (gBetween [(e, 1)] (.cap c 1) [] :
            _ ⟶ DiagramCategory.mk [(e, 1)]))
        - lin k (
          (gBetween [(c, 1)] (.crossing (e, 1) (c, -1)) [] : DiagramCategory.mk
            [(c, 1), (e, 1), (c, -1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1), (e, 1)]) ≫
          (gBetween [] (.cap c 1) [(e, 1)] :
            _ ⟶ DiagramCategory.mk [(e, 1)]))) := by
  have fork := PitchforkRelation.cap (P := prm) c e 1 1
  have signs : ((1 : ℤˣ) = -1) = False := eq_false (by decide)
  simp only [pitchforkLeft, pitchforkRight, and_self, if_true, signs, and_false,
    if_false, one_smul] at fork
  exact fork

/-! ### Which bubbles are zero and which are one -/

/-- A circle has degree zero exactly when it carries `bubbleDots` dots, and negative degree exactly
when it carries fewer. -/
theorem degree_bubble_sign (wt : X) (c : I) (o : Bool) (q : ℕ) :
    (degree S wt (bubble c o q) = 0 ↔
        (q : ℤ) = bubbleDots D wt c o) ∧
      (degree S wt (bubble c o q) < 0 ↔
        (q : ℤ) < bubbleDots D wt c o) := by
  obtain ⟨half, halfPos, form⟩ := S.exists_form_simpleRoot_self c
  have normPos : (0 : ℚ) < 2 * half := by positivity
  rw [degree_bubble_dots, form]
  constructor
  · rw [mul_eq_zero, or_iff_left normPos.ne', Int.cast_eq_zero, sub_eq_zero]
  · rw [← sub_neg (a := (q : ℤ))]
    constructor
    · intro below
      by_contra high
      exact absurd below
        (not_lt.2 (mul_nonneg (by exact_mod_cast not_lt.1 high) normPos.le))
    · intro few
      exact mul_neg_of_neg_of_pos (by exact_mod_cast few) normPos

/-- If the coroot of `c` takes the value `q + 1` at `wt`, then the circle whose left side points
down equals one when it has `q` dots, and vanishes when it has fewer. -/
theorem bubble_false_values (wt : X) (c : I) (q : ℕ)
    (level : D.pairing (D.simpleCoroot c) wt = q + 1) :
    BubbleRelation (k := k) S wt
        (lin k (bubble c false q) - lin k (𝟙 _)) ∧
      ∀ m < q, BubbleRelation (k := k) S wt (lin k (bubble c false m)) := by
  constructor
  · refine .zero wt c false q ((degree_bubble_sign wt c false q).1.2 ?_)
    simp [bubbleDots, level]
  · intro m few
    refine .neg wt c false m ((degree_bubble_sign wt c false m).2.2 ?_)
    simp only [bubbleDots, level]
    omega

/-- If the coroot of `c` takes the value `-(q + 1)` at `wt`, then the circle whose right side points
down equals one when it has `q` dots, and vanishes when it has fewer. -/
theorem bubble_true_values (wt : X) (c : I) (q : ℕ)
    (level : D.pairing (D.simpleCoroot c) wt = -(q + 1)) :
    BubbleRelation (k := k) S wt
        (lin k (bubble c true q) - lin k (𝟙 _)) ∧
      ∀ m < q, BubbleRelation (k := k) S wt (lin k (bubble c true m)) := by
  constructor
  · refine .zero wt c true q ((degree_bubble_sign wt c true q).1.2 ?_)
    simp [bubbleDots, level]
  · intro m few
    refine .neg wt c true m ((degree_bubble_sign wt c true m).2.2 ?_)
    simp only [bubbleDots, level]
    omega

/-- A circle on its own is one of the relations on single bubbles only if its degree is
negative. -/
theorem bubbleRelation_lin_iff [Nontrivial k] (wt : X) (c : I) (o : Bool) (q : ℕ) :
    BubbleRelation (k := k) S wt (lin k (bubble c o q)) ↔
      degree S wt (bubble c o q) < 0 := by
  refine ⟨fun rel => ?_, fun below => .neg wt c o q below⟩
  generalize same : lin k (bubble c o q) = ρ at rel
  cases rel with
  | neg c₁ o₁ q₁ below => rwa [lin_injective same]
  | zero c₁ o₁ q₁ flat =>
    have counted := congrArg flatCoeff same
    rw [map_sub, flatCoeff_bubble, flatCoeff_bubble,
      flatCoeff_single, if_pos (pieceCount_id _)] at counted
    simp at counted

/-! ### The curl and double-crossing relations at the weights one and minus one -/

/-- Let the coroot of `c` take the value `1` at `wt`. A crossing followed by a cap is the oppositely
oriented cap above a circle with one dot, minus that same cap with a dot on it; a cup followed by a
crossing is zero. -/
theorem curl_weight_one (wt : X) (c : I)
    (level : D.pairing (D.simpleCoroot c) wt = 1) :
    CurlRelation (k := k) D wt
      (w := [(c, -1), (c, 1)]) (w' := [])
      (lin k (
          (gBetween [] (.crossing (c, -1) (c, 1)) [] : DiagramCategory.mk
            [(c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
          (gBetween [] (.cap c 1) [] :
            _ ⟶ DiagramCategory.mk []))
        + lin k (
          (gBetween [] (.dot (c, -1)) [(c, 1)] : DiagramCategory.mk
            [(c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
          (gBetween [] (.cap c (-1)) [] :
            _ ⟶ DiagramCategory.mk []))
        - lin k (
          (gBetween [] (.cap c (-1)) [] : DiagramCategory.mk
            [(c, -1), (c, 1)] ⟶ DiagramCategory.mk []) ≫
          bubble c false 1)) ∧
    CurlRelation (k := k) D wt
      (w := []) (w' := [(c, 1), (c, -1)])
      (lin k (
          (gBetween [] (.cup c (-1)) [] : DiagramCategory.mk
            [] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
          (gBetween [] (.crossing (c, -1) (c, 1)) [] :
            _ ⟶ DiagramCategory.mk [(c, 1), (c, -1)]))) := by
  have cupRel := CurlRelation.cup (k := k) (D := D) wt c
  rw [level] at cupRel
  refine ⟨?_, by simpa using cupRel⟩
  have fake := bubbleSeries_fake (k := k) (D := D) wt c true (by simp [bubbleDots, level])
  have dotless : bubbleDots D wt c (!true) = 0 := by simp [bubbleDots, level]
  have two : ((1 : ℤ) + 1).toNat = 2 := rfl
  have oneDot : dotsAt [] c [(c, 1)] ((1 : ℤ).toNat - 0) =
      gAt [] (.dot (c, -1)) [(c, 1)] := dotsAt_one [] [(c, 1)] c
  have capRel := CurlRelation.cap (k := k) (D := D) wt c
  rw [level, two, Finset.sum_range_succ, Finset.sum_range_one, fake.1, fake.2, dotless,
    Preadditive.comp_neg, Category.comp_id, ← add_assoc, ← sub_eq_add_neg] at capRel
  rw [oneDot] at capRel
  rw [lin_comp _ (bubble c false 1)]
  exact capRel

/-- Let the coroot of `c` take the value `-1` at `wt`. A crossing followed by a cap is zero; a cup
followed by a crossing is the oppositely oriented cup with a dot on it, minus that same cup next to
a circle with one dot. -/
theorem curl_weight_neg_one (wt : X) (c : I)
    (level : D.pairing (D.simpleCoroot c) wt = -1) :
    CurlRelation (k := k) D wt
      (w := [(c, -1), (c, 1)]) (w' := [])
      (lin k (
          (gBetween [] (.crossing (c, -1) (c, 1)) [] : DiagramCategory.mk
            [(c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
          (gBetween [] (.cap c 1) [] :
            _ ⟶ DiagramCategory.mk []))) ∧
    CurlRelation (k := k) D wt
      (w := []) (w' := [(c, 1), (c, -1)])
      (lin k (
          (gBetween [] (.cup c (-1)) [] : DiagramCategory.mk
            [] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
          (gBetween [] (.crossing (c, -1) (c, 1)) [] :
            _ ⟶ DiagramCategory.mk [(c, 1), (c, -1)]))
        - lin k (
          (gBetween [] (.cup c 1) [] : DiagramCategory.mk
            [] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
          (gBetween [(c, 1)] (.dot (c, -1)) [] :
            _ ⟶ DiagramCategory.mk [(c, 1), (c, -1)]))
        + lin k (bubble c true 1 ≫
          (gBetween [] (.cup c 1) [] : DiagramCategory.mk
            [] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]))) := by
  have capRel := CurlRelation.cap (k := k) (D := D) wt c
  rw [level] at capRel
  refine ⟨by simpa using capRel, ?_⟩
  have fake := bubbleSeries_fake (k := k) (D := D) wt c false (by simp [bubbleDots, level])
  have dotless : bubbleDots D wt c (!false) = 0 := by simp [bubbleDots, level]
  have two : ((1 : ℤ) - -1).toNat = 2 := rfl
  have oneDot : dotsAt [(c, 1)] c [] ((- -1 : ℤ).toNat - 0) =
      gAt [(c, 1)] (.dot (c, -1)) [] := dotsAt_one [(c, 1)] [] c
  have cupRel := CurlRelation.cup (k := k) (D := D) wt c
  rw [level, two, Finset.sum_range_succ, Finset.sum_range_one, fake.1, fake.2, dotless,
    Preadditive.neg_comp, Category.id_comp, ← sub_eq_add_neg, ← sub_add] at cupRel
  rw [oneDot] at cupRel
  rw [lin_comp (bubble c true 1)]
  exact cupRel

/-- Let the coroot of `c` take the value `1` at `wt`. On a downward strand followed by an upward
one, the identity is a cap below a cup minus the double crossing; on an upward strand followed by a
downward one, it is just minus the double crossing. -/
theorem doubleCrossing_weight_one (wt : X) (c : I)
    (level : D.pairing (D.simpleCoroot c) wt = 1) :
    DoubleCrossingRelation (k := k) D wt
      (w := [(c, -1), (c, 1)]) (w' := [(c, -1), (c, 1)])
      (lin k (𝟙 _)
        + lin k (
          (gBetween [] (.crossing (c, -1) (c, 1)) [] : DiagramCategory.mk
            [(c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
          (gBetween [] (.crossing (c, 1) (c, -1)) [] :
            _ ⟶ DiagramCategory.mk [(c, -1), (c, 1)]))
        - lin k (
          (gBetween [] (.cap c (-1)) [] : DiagramCategory.mk
            [(c, -1), (c, 1)] ⟶ DiagramCategory.mk []) ≫
          (gBetween [] (.cup c (-1)) [] :
            _ ⟶ DiagramCategory.mk [(c, -1), (c, 1)]))) ∧
    DoubleCrossingRelation (k := k) D wt
      (w := [(c, 1), (c, -1)]) (w' := [(c, 1), (c, -1)])
      (lin k (𝟙 _)
        + lin k (
          (gBetween [] (.crossing (c, 1) (c, -1)) [] : DiagramCategory.mk
            [(c, 1), (c, -1)] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
          (gBetween [] (.crossing (c, -1) (c, 1)) [] :
            _ ⟶ DiagramCategory.mk [(c, 1), (c, -1)]))) := by
  have upDown := DoubleCrossingRelation.doubleRight (k := k) (D := D) wt c
  rw [level] at upDown
  refine ⟨?_, by simpa using upDown⟩
  have leading : bubbleSeries (k := k) D wt c true 0 = 𝟙 _ :=
    (bubbleSeries_fake wt c true (by simp [bubbleDots, level])).1
  have single : (1 : ℤ).toNat = 1 := rfl
  have downUp := DoubleCrossingRelation.doubleLeft (k := k) (D := D) wt c
  rw [level, single, Finset.sum_range_one, Nat.sub_zero, Finset.sum_range_one,
    leading, Category.id_comp, ← lin_comp] at downUp
  exact downUp

/-- When the coroot of `c` takes the value `-1` at `wt`, the same relations hold with the upward and
the downward strand interchanged. -/
theorem doubleCrossing_weight_neg_one (wt : X) (c : I)
    (level : D.pairing (D.simpleCoroot c) wt = -1) :
    DoubleCrossingRelation (k := k) D wt
      (w := [(c, 1), (c, -1)]) (w' := [(c, 1), (c, -1)])
      (lin k (𝟙 _)
        + lin k (
          (gBetween [] (.crossing (c, 1) (c, -1)) [] : DiagramCategory.mk
            [(c, 1), (c, -1)] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
          (gBetween [] (.crossing (c, -1) (c, 1)) [] :
            _ ⟶ DiagramCategory.mk [(c, 1), (c, -1)]))
        - lin k (
          (gBetween [] (.cap c 1) [] : DiagramCategory.mk
            [(c, 1), (c, -1)] ⟶ DiagramCategory.mk []) ≫
          (gBetween [] (.cup c 1) [] :
            _ ⟶ DiagramCategory.mk [(c, 1), (c, -1)]))) ∧
    DoubleCrossingRelation (k := k) D wt
      (w := [(c, -1), (c, 1)]) (w' := [(c, -1), (c, 1)])
      (lin k (𝟙 _)
        + lin k (
          (gBetween [] (.crossing (c, -1) (c, 1)) [] : DiagramCategory.mk
            [(c, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
          (gBetween [] (.crossing (c, 1) (c, -1)) [] :
            _ ⟶ DiagramCategory.mk [(c, -1), (c, 1)]))) := by
  have downUp := DoubleCrossingRelation.doubleLeft (k := k) (D := D) wt c
  rw [level] at downUp
  refine ⟨?_, by simpa using downUp⟩
  have leading : bubbleSeries (k := k) D wt c false 0 = 𝟙 _ :=
    (bubbleSeries_fake wt c false (by simp [bubbleDots, level])).1
  have single : (- -1 : ℤ).toNat = 1 := rfl
  have upDown := DoubleCrossingRelation.doubleRight (k := k) (D := D) wt c
  rw [level, single, Finset.sum_range_one, Nat.sub_zero, Finset.sum_range_one,
    leading, Category.id_comp, ← lin_comp] at upDown
  exact upDown

/-! ### Commuting `Eᵢ` past `Fⱼ` in `U` -/

/-- The 2-morphism of `U` that a single diagram represents. -/
def sanityClass (prm : QParameters S k) {src tgt : X}
    {f g : OneMorphism D src tgt}
    (d : DiagramCategory.mk f.1 ⟶ DiagramCategory.mk g.1) :
    (UHomCategory.functor prm src tgt).obj f ⟶
      (UHomCategory.functor prm src tgt).obj g :=
  (UHomCategory.functor prm src tgt).map (sanityTwo k d)

/-- The 2-morphism of a stack of two diagrams is the composite of their 2-morphisms. -/
theorem sanityClass_comp (prm : QParameters S k) {src tgt : X}
    {f g h : OneMorphism D src tgt}
    (d : DiagramCategory.mk f.1 ⟶ DiagramCategory.mk g.1)
    (e : DiagramCategory.mk g.1 ⟶ DiagramCategory.mk h.1) :
    sanityClass prm d ≫ sanityClass prm e =
      sanityClass prm (f := f) (g := h) (d ≫ e) := by
  refine ((UHomCategory.functor prm src tgt).map_comp _ _).symm.trans <|
    congrArg (UHomCategory.functor prm src tgt).map ?_
  refine (Free.single_comp_single k
    (BlankHomCategory D src tgt) _ _ 1 1).trans ?_
  rw [mul_one]
  rfl

/-- When the ideal contains one diagram minus a multiple of another, the corresponding
equation holds in `U`. -/
theorem sanityClass_eq (prm : QParameters S k) {src tgt : X}
    {f g : OneMorphism D src tgt}
    {d e : DiagramCategory.mk f.1 ⟶ DiagramCategory.mk g.1} {r : k}
    (mem : InIdeal D (uRelations prm) src (lin k d - r • lin k e)) :
    sanityClass prm (f := f) (g := g) d =
      r • sanityClass prm e := by
  refine (u_map_eq_iff prm _ (r • sanityTwo k e)).2 ?_
  change InIdeal D (uRelations prm) src (forgetWeights k f g (_ - _))
  rw [map_sub, map_smul, forgetWeights_sanityTwo, forgetWeights_sanityTwo]
  exact mem

/-- For distinct colours `c` and `e`, the 1-morphisms `E_c F_e` and `F_e E_c` of `U` are
isomorphic. -/
theorem u_EF_iso_FE (prm : QParameters S k) {c e : I} (ne : c ≠ e) {src tgt : X}
    (ef : src + D.wordWeight [(c, 1), (e, -1)] = tgt)
    (fe : src + D.wordWeight [(e, -1), (c, 1)] = tgt) :
    Nonempty (
      (UHomCategory.functor prm src tgt).obj (⟨_, ef⟩ : OneMorphism D src tgt) ≅
        (UHomCategory.functor prm src tgt).obj (⟨_, fe⟩ : OneMorphism D src tgt)) := by
  have inIdeal : ∀ {x y : Word I} {ρ : LocalHom k x y}, MixedRelation prm ρ →
      InIdeal D (uRelations prm) src ρ := fun {_ _ _} rel =>
    .rel ((figureRelations_le prm src _).2.2.2.2.2
      ((figureRelations_le prm src _).2.2.2.2.1 rel))
  obtain ⟨u, scalar⟩ := Sanity.qParameters_isUnit_t D S prm ne
  have cancel : (↑u⁻¹ : k) * (u : k) = 1 := by simp
  -- Crossing twice multiplies the identity by the unit `u`, in either order.
  have twiceEF := sanityClass_eq prm (f := ⟨_, ef⟩) (g := ⟨_, ef⟩)
    (inIdeal (mixed_scalars prm ne).1)
  rw [← sanityClass_comp prm (g := ⟨_, fe⟩), ← scalar] at twiceEF
  have twiceFE := sanityClass_eq prm (f := ⟨_, fe⟩) (g := ⟨_, fe⟩)
    (inIdeal (mixed_scalars prm ne).2)
  rw [← sanityClass_comp prm (g := ⟨_, ef⟩), ← scalar] at twiceFE
  -- Dividing one of the crossings by `u` therefore makes it inverse to the other.
  refine ⟨⟨sanityClass prm (gAt [] (.crossing (c, 1) (e, -1)) []),
    (↑u⁻¹ : k) • sanityClass prm (gAt [] (.crossing (e, -1) (c, 1)) []),
    ?_, ?_⟩⟩
  · rw [Linear.comp_smul]
    refine (congrArg ((↑u⁻¹ : k) • ·) twiceEF).trans ?_
    rw [smul_smul, cancel, one_smul]
    rfl
  · rw [Linear.smul_comp]
    refine (congrArg ((↑u⁻¹ : k) • ·) twiceFE).trans ?_
    rw [smul_smul, cancel, one_smul]
    rfl

/-- A combination of the defects of `f ≫ g` and `g ≫ f` from their scalars `u` and `r` that
gives the identity of `x` times `r - u`. -/
theorem sanity_sub_smul_id {𝒞 : Type*}
    [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    {x y : 𝒞} (f : x ⟶ y) (g : y ⟶ x) (u : kˣ) (r : k) :
    (r - u) • 𝟙 x =
      (-(↑u⁻¹ : k)) •
          ((f ≫ (g ≫ f - r • 𝟙 y)) ≫ g)
        + (↑u⁻¹ : k) •
          ((f ≫ g - (u : k) • 𝟙 x) ≫ f ≫ g)
        + ((↑u⁻¹ : k) * (u - r)) •
          (f ≫ g - (u : k) • 𝟙 x) := by
  have cancel : (↑u⁻¹ : k) * u = 1 := u.inv_mul
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp, Category.assoc]
  match_scalars <;> first | ring1 | linear_combination (u - r) * cancel

/-- **Both mixed scalars are the same.**  Whatever the other relations are, let the double crossing
act on `E_c F_e` by an invertible scalar `s`, as in (2.5a), and on `F_e E_c` by a scalar `r`. Then
`r - s` kills `E_c F_e`. So (2.5b) must carry the scalar of (2.5a), where the colour of the upward
strand is written first. -/
theorem mixed_scalar_forced
    {rels : X → ∀ {x y : Word I}, LocalHom k x y → Prop}
    {wt : X} {c e : I} {r s : k} (unit : IsUnit s)
    (upDown : InIdeal D rels wt
      (lin k (
          (gBetween [] (.crossing (c, 1) (e, -1)) [] : DiagramCategory.mk
            [(c, 1), (e, -1)] ⟶ DiagramCategory.mk [(e, -1), (c, 1)]) ≫
          (gBetween [] (.crossing (e, -1) (c, 1)) [] :
            _ ⟶ DiagramCategory.mk [(c, 1), (e, -1)]))
        - s • lin k (𝟙 _)))
    (downUp : InIdeal D rels wt
      (lin k (
          (gBetween [] (.crossing (e, -1) (c, 1)) [] : DiagramCategory.mk
            [(e, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (e, -1)]) ≫
          (gBetween [] (.crossing (c, 1) (e, -1)) [] :
            _ ⟶ DiagramCategory.mk [(e, -1), (c, 1)]))
        - r • lin k (𝟙 _))) :
    InIdeal D rels wt
      ((r - s) • lin k
        (𝟙 (DiagramCategory.mk [(c, 1), (e, -1)]))) := by
  obtain ⟨u, rfl⟩ := unit
  rw [lin_comp, lin_id] at upDown downUp
  rw [lin_id]
  have expansion := sanity_sub_smul_id (𝒞 := Free k (DiagramCategory I))
    (lin k (gBetween [] (.crossing (c, 1) (e, -1)) [] : DiagramCategory.mk
      [(c, 1), (e, -1)] ⟶ DiagramCategory.mk [(e, -1), (c, 1)]))
    (lin k (gBetween [] (.crossing (e, -1) (c, 1)) [] : DiagramCategory.mk
      [(e, -1), (c, 1)] ⟶ DiagramCategory.mk [(c, 1), (e, -1)])) u r
  refine expansion ▸ ?_
  refine .add (.add ?_ ?_) (.smul _ upDown)
  · exact .smul _ (.comp_above _ (.comp_below _ downUp))
  · exact .smul _ (.comp_above _ upDown)

/-- `U` sends a 2-morphism to zero as soon as its combination of diagrams lies in the
ideal. -/
theorem sanityMap_eq_zero (prm : QParameters S k)
    {src tgt : X} {f g : OneMorphism D src tgt} {a : TwoMorphism k f g}
    (mem : InIdeal D (uRelations prm) src
      (forgetWeights k f g a)) :
    (UHomCategory.functor prm src tgt).map a = 0 := by
  refine ((u_map_eq_iff prm a 0).2 ?_).trans
    ((UHomCategory.functor prm src tgt).map_zero _ _)
  rw [sub_zero]
  exact mem

/-- When the coroot of `c` takes the value `1` at `wt`, the 1-morphism `F_c E_c` of `U` is the direct
sum of `E_c F_c` and the identity. -/
theorem u_FE_biproduct (prm : QParameters S k) (c : I) {wt : X}
    (level : D.pairing (D.simpleCoroot c) wt = 1)
    (fe : wt + D.wordWeight [(c, -1), (c, 1)] = wt)
    (ef : wt + D.wordWeight [(c, 1), (c, -1)] = wt) :
    ∃ bicone : Limits.BinaryBicone
        ((UHomCategory.functor prm wt wt).obj
          (⟨_, ef⟩ : OneMorphism D wt wt))
        ((UHomCategory.functor prm wt wt).obj
          (OneMorphism.id (D := D) wt)),
      bicone.pt =
          (UHomCategory.functor prm wt wt).obj
            (⟨_, fe⟩ : OneMorphism D wt wt) ∧
        Nonempty bicone.IsBilimit := by
  have fromCurl : ∀ {x y : Word I} {ρ : LocalHom k x y},
      CurlRelation D wt ρ → InIdeal D (uRelations prm) wt ρ :=
    fun {_ _ _} rel => .rel <|
      (figureRelations_le prm wt _).2.2.2.2.2 <|
        (figureRelations_le prm wt _).2.2.1 rel
  have fromDouble : ∀ {x y : Word I} {ρ : LocalHom k x y},
      DoubleCrossingRelation D wt ρ → InIdeal D (uRelations prm) wt ρ :=
    fun {_ _ _} rel => .rel <|
      (figureRelations_le prm wt _).2.2.2.2.2 <|
        (figureRelations_le prm wt _).2.2.2.1 rel
  let dnUp : OneMorphism D wt wt := ⟨_, fe⟩
  let upDn : OneMorphism D wt wt := ⟨_, ef⟩
  -- The projections and inclusions come from the crossings, the cap and the cup.
  let over := sanityClass prm (f := dnUp) (g := upDn)
    (gAt [] (.crossing (c, -1) (c, 1)) [])
  let back := sanityClass prm (f := upDn) (g := dnUp)
    (gAt [] (.crossing (c, 1) (c, -1)) [])
  let close := sanityClass prm (f := dnUp) (g := OneMorphism.id (D := D) wt)
    (gAt [] (.cap c (-1)) [])
  let create := sanityClass prm (f := OneMorphism.id (D := D) wt) (g := dnUp)
    (gAt [] (.cup c (-1)) [])
  have total : 𝟙 _ + over ≫ back - close ≫ create = 0 := by
    have vanish := sanityMap_eq_zero prm (f := dnUp) (g := dnUp)
      (a := sanityTwo k (𝟙 _)
        + sanityTwo k
          (gAt [] (.crossing (c, -1) (c, 1)) [] ≫ gAt [] (.crossing (c, 1) (c, -1)) [])
        - sanityTwo k (gAt [] (.cap c (-1)) [] ≫ gAt [] (.cup c (-1)) []))
      (by
        rw [map_sub, map_add, forgetWeights_sanityTwo, forgetWeights_sanityTwo,
          forgetWeights_sanityTwo]
        exact fromDouble (doubleCrossing_weight_one wt c level).1)
    rw [Functor.map_sub, Functor.map_add] at vanish
    refine Eq.trans ?_ vanish
    exact congrArg₂ (· - ·)
      (congrArg (_ + ·) (sanityClass_comp prm _ _))
      (sanityClass_comp prm _ _)
  have negative : 𝟙 _ + back ≫ over = 0 := by
    have vanish := sanityMap_eq_zero prm (f := upDn) (g := upDn)
      (a := sanityTwo k (𝟙 _)
        + sanityTwo k
          (gAt [] (.crossing (c, 1) (c, -1)) [] ≫ gAt [] (.crossing (c, -1) (c, 1)) []))
      (by
        rw [map_add, forgetWeights_sanityTwo, forgetWeights_sanityTwo]
        exact fromDouble (doubleCrossing_weight_one wt c level).2)
    rw [Functor.map_add] at vanish
    refine Eq.trans ?_ vanish
    exact congrArg (_ + ·)
      (sanityClass_comp prm _ _)
  have backOver : back ≫ over = -𝟙 _ := eq_neg_of_add_eq_zero_right negative
  have createOver : create ≫ over = 0 := by
    refine (sanityClass_comp prm _ _).trans <|
      sanityMap_eq_zero prm ?_
    rw [forgetWeights_sanityTwo]
    exact fromCurl (curl_weight_one wt c level).2
  have createClose : create ≫ close = 𝟙 _ := by
    refine (sanityClass_comp prm _ _).trans <|
      u_bubble_eq_id prm wt c false 0 <|
        (degree_bubble_sign wt c false 0).1.2 ?_
    simp [bubbleDots, level]
  have backClose : back ≫ close = 0 := by
    have twice : back ≫ over ≫ back ≫ close = -(back ≫ close) := by
      rw [← Category.assoc, backOver, Preadditive.neg_comp, Category.id_comp]
    have sandwich := congrArg (fun z => back ≫ z ≫ close) total
    simp only [Category.assoc, Category.id_comp, Category.comp_id,
      Preadditive.add_comp, Preadditive.sub_comp, Limits.comp_zero, Limits.zero_comp,
      createClose, add_sub_cancel_left, twice, neg_eq_zero] at sandwich
    exact sandwich
  refine ⟨{ pt := _
            fst := -over
            snd := close
            inl := back
            inr := create
            inl_fst := ?_
            inl_snd := backClose
            inr_fst := ?_
            inr_snd := createClose }, rfl, ⟨Limits.isBinaryBilimitOfTotal _ ?_⟩⟩
  · rw [Preadditive.comp_neg, backOver, neg_neg]
  · rw [Preadditive.comp_neg, createOver, neg_zero]
  · rw [← sub_eq_zero, ← neg_eq_zero, ← total]
    simp
    abel

/-! ### Rotating dots and crossings -/

/-- A dot can be moved from one leg of a cup to the other. -/
theorem dot_round_cup (prm : QParameters S k) (wt : X) (c : I) :
    InIdeal D (fun _ {_ _} ρ => AdjunctionRelation prm ρ) wt
      (w := []) (w' := [(c, -1), (c, 1)])
      (lin k (
          (gBetween [] (.cup c (-1)) [] : DiagramCategory.mk
            [] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
          (gBetween [] (.dot (c, -1)) [(c, 1)] : _ ⟶
            DiagramCategory.mk [(c, -1), (c, 1)]))
        - lin k (
          (gBetween [] (.cup c (-1)) [] : DiagramCategory.mk
            [] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
          (gBetween [(c, -1)] (.dot (c, 1)) [] : _ ⟶
            DiagramCategory.mk [(c, -1), (c, 1)]))) :=
  isHalfTurn_lin_iff.1
    (isHalfTurn_dot (P := prm) (fun rel => rel) c) wt

/-- Carrying the downward crossing of `c` and `e` rightwards along two nested cups turns it into the
upward crossing, multiplied by the parameter `t` of `e` and `c`. -/
theorem crossing_round_right (prm : QParameters S k) (wt : X) (c e : I) :
    InIdeal D (fun _ {_ _} ρ => AdjunctionRelation prm ρ) wt
      (w := []) (w' := [(e, -1), (c, -1), (e, 1), (c, 1)])
      (lin k (
          (gBetween [] (.cup c (-1)) [] : DiagramCategory.mk
            [] ⟶ DiagramCategory.mk [(c, -1), (c, 1)]) ≫
          (gBetween [(c, -1)] (.cup e (-1)) [(c, 1)] : _ ⟶
            DiagramCategory.mk [(c, -1), (e, -1), (e, 1), (c, 1)]) ≫
          (gBetween [] (.crossing (c, -1) (e, -1)) [(e, 1), (c, 1)] : _ ⟶
            DiagramCategory.mk [(e, -1), (c, -1), (e, 1), (c, 1)]))
        - prm.t e c • lin k (
          (gBetween [] (.cup e (-1)) [] : DiagramCategory.mk
            [] ⟶ DiagramCategory.mk [(e, -1), (e, 1)]) ≫
          (gBetween [(e, -1)] (.cup c (-1)) [(e, 1)] : _ ⟶
            DiagramCategory.mk [(e, -1), (c, -1), (c, 1), (e, 1)]) ≫
          (gBetween [(e, -1), (c, -1)] (.crossing (c, 1) (e, 1)) [] : _ ⟶
            DiagramCategory.mk [(e, -1), (c, -1), (e, 1), (c, 1)]))) :=
  isHalfTurn_smul_iff.1
    (isHalfTurn_crossing (P := prm) (fun rel => rel) c e) wt

/-- Carrying it leftwards gives the parameter `t` of `c` and `e` as the factor. So the crossing is
cyclic only up to the scalars that occur in the pitchfork relations. -/
theorem crossing_round_left (prm : QParameters S k) (wt : X) (c e : I) :
    InIdeal D (fun _ {_ _} ρ => AdjunctionRelation prm ρ) wt
      (w := []) (w' := [(e, 1), (c, 1), (e, -1), (c, -1)])
      (lin k (
          (gBetween [] (.cup e 1) [] : DiagramCategory.mk
            [] ⟶ DiagramCategory.mk [(e, 1), (e, -1)]) ≫
          (gBetween [(e, 1)] (.cup c 1) [(e, -1)] : _ ⟶
            DiagramCategory.mk [(e, 1), (c, 1), (c, -1), (e, -1)]) ≫
          (gBetween [(e, 1), (c, 1)] (.crossing (c, -1) (e, -1)) [] : _ ⟶
            DiagramCategory.mk [(e, 1), (c, 1), (e, -1), (c, -1)]))
        - prm.t c e • lin k (
          (gBetween [] (.cup c 1) [] : DiagramCategory.mk
            [] ⟶ DiagramCategory.mk [(c, 1), (c, -1)]) ≫
          (gBetween [(c, 1)] (.cup e 1) [(c, -1)] : _ ⟶
            DiagramCategory.mk [(c, 1), (e, 1), (e, -1), (c, -1)]) ≫
          (gBetween [] (.crossing (c, 1) (e, 1)) [(e, -1), (c, -1)] : _ ⟶
            DiagramCategory.mk [(e, 1), (c, 1), (e, -1), (c, -1)]))) := by
  -- Far apart cups may be created in any order.
  have reorder :
      gAt [] (.cup c 1) [] ≫ gAt [] (.cup e 1) [(c, 1), (c, -1)] =
        gAt [] (.cup e 1) [] ≫
          gAt [(e, 1), (e, -1)] (.cup c 1) [] :=
    (Slice.exchange [] [] [] (.cup e 1) (.cup c 1)
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).symm
  -- Within the cup of colour `c`, the pitchfork contributes the scalar.
  have scaled : pitchforkLeft prm e c 1 1 = prm.t c e := if_pos ⟨rfl, rfl⟩
  have unscaled : pitchforkRight prm e c 1 1 = 1 := if_neg (by decide)
  have forkC : AdjunctionRelation prm _ := .pitchfork (.cup e c 1 1)
  rw [scaled, unscaled] at forkC
  have memC := InIdeal.inside (D := D)
    (R := fun _ {_ _} ρ => AdjunctionRelation prm ρ) (L := wt)
    [] [(c, -1)] (gAt [] (.cup c 1) []) (𝟙 _) (.rel forkC)
  rw [one_smul] at memC
  -- Within the cup of colour `e`, it contributes none.
  have trivialScalars := (pitchfork_scalars prm c e 1).2.2
  have forkE : AdjunctionRelation prm _ := .pitchfork (.cup c e 1 (-1))
  rw [trivialScalars.1, trivialScalars.2, one_smul, one_smul] at forkE
  have memE := InIdeal.inside_sub (D := D)
    (R := fun _ {_ _} ρ => AdjunctionRelation prm ρ) (L := wt)
    [(e, 1)] [] (gAt [] (.cup e 1) []) (𝟙 _) (.rel forkE)
  exact memE.sub_comm.sub_trans
    (.sub_of_eq
      (congrArg (· ≫ gAt [(e, 1)] (.crossing (e, -1) (c, 1)) [(c, -1)]) reorder.symm)
      memC.sub_comm)

/-! ### The quiver Hecke relations on upward strands -/

/-- The quiver Hecke relations on upward strands, with their signs and scalars, follow from
biadjunction and the same relations on downward strands, by means of a half turn. -/
theorem quiverHecke_of_downward (prm : QParameters S k) (wt : X)
    {x y : Word I} {ρ : LocalHom k x y}
    (hecke : QuiverHeckeRelation prm ρ) :
    InIdeal D
      (fun _ {bot _} σ =>
        AdjunctionRelation prm σ ∨
          QuiverHeckeRelation prm σ ∧ ∀ strand ∈ bot, strand.2 = -1)
      wt ρ :=
  hecke.inIdeal Or.inl
    (fun rel down => Or.inr ⟨rel, down⟩)
    (fun ne => Sanity.qParameters_isUnit_t D S prm ne) wt

/-! ### Scalar values of diagrams on an ideal -/

/-- A multiplicative value that kills every relation kills the whole ideal. -/
theorem diagramValue_eq_zero_of_inIdeal (val : Generator I → k)
    {R : X → ∀ {x y : Word I}, LocalHom k x y → Prop}
    (kills : ∀ {wt : X} {x y : Word I} {ρ : LocalHom k x y},
      R wt ρ → diagramValue val ρ = 0)
    {wt : X} {x y : Word I} {ρ : LocalHom k x y}
    (mem : InIdeal D R wt ρ) :
    diagramValue val ρ = 0 := by
  induction mem with
  | rel holds => exact kills holds
  | zero => exact map_zero _
  | add _ _ left right => rw [map_add, left, right, add_zero]
  | smul r _ step => rw [map_smul, step, smul_zero]
  | compLeft z _ step => rw [diagramValue_comp, step, mul_zero]
  | compRight z _ step => rw [diagramValue_comp, step, zero_mul]
  | whiskerLeft z _ step => exact (diagramValue_whisker val _ _ _ _ _).trans step
  | whiskerRight z _ step => exact (diagramValue_whisker val _ _ _ _ _).trans step

/-- The ideal of the relations (2.5) contains a multiple of the crossing of `E_c` and `F_e` only if
the factor is zero. -/
theorem mixed_crossing_not_mem (prm : QParameters S k) (wt : X) (c e : I) {r : k}
    (mem : InIdeal D (fun _ {_ _} ρ => MixedRelation prm ρ) wt
      (r • lin k
        (gBetween [] (.crossing (c, 1) (e, -1)) [] : DiagramCategory.mk
          [(c, 1), (e, -1)] ⟶ DiagramCategory.mk [(e, -1), (c, 1)]))) :
    r = 0 := by
  -- Let a crossing of a downward with an upward strand carry all of the scalar.
  let weight : Generator I → k := fun
    | .crossing s s' =>
      if s.2 = -1 ∧ s'.2 = 1 then prm.t s'.1 s.1 else 1
    | _ => 1
  have vanish := diagramValue_eq_zero_of_inIdeal weight (fun {_ _ _ _} rel => by
    cases rel <;>
      rw [map_sub, map_smul,
        diagramValue_single, diagramValue_single,
        pieceProduct_comp, pieceProduct_hom, pieceProduct_hom, pieceProduct_id] <;>
      simp [weight]) mem
  rw [map_smul, diagramValue_single, pieceProduct_hom] at vanish
  simpa [weight] using vanish

/-! ### Two strands of one colour acting on `k²` -/

open scoped Classical in
/-- The matrix of a slice. Only slices on two downward strands of the colour `c` have a
nonzero one: the two dots act by nilpotent matrices that differ by a sign, and the crossing acts by
the transposed matrix. -/
def sanityNil (k : Type*) [CommRing k] (c : I)
    {x y : Word I} (piece : Slice x y) :
    Matrix (Fin 2) (Fin 2) k :=
  if x = [(c, -1), (c, -1)] ∧
      y = [(c, -1), (c, -1)] then
    match piece.gen with
    | .crossing _ _ => !![0, 0; 1, 0]
    | .dot _ =>
      if piece.left = [] then
        !![0, -1; 0, 0]
      else
        !![0, 1; 0, 0]
    | _ => 0
  else 0

/-- The matrices of slices, extended multiplicatively to every diagram up to isotopy. -/
def sanityNilFunctor (k : Type*) [CommRing k] (c : I) :
    DiagramCategory I ⥤
      SingleObj (Matrix (Fin 2) (Fin 2) k) :=
  CategoryTheory.Quotient.lift _
    (Paths.lift
      { obj := fun _ => SingleObj.star _
        map := fun {_ _} piece => sanityNil k c piece })
    (by
      intro x y d₁ d₂ iso
      induction iso with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
      | comp _ _ ih ih' => rw [Functor.map_comp, Functor.map_comp, ih, ih']
      | @exchange lw mw rt γ δ bot mid mid' top s₁ s₂ s₃ s₄ h₁ h₂ h₃ h₄ =>
        obtain ⟨left₁, gen₁, right₁⟩ := h₁
        obtain ⟨left₂, gen₂, -⟩ := h₂
        obtain ⟨left₃, gen₃, -⟩ := h₃
        obtain ⟨left₄, gen₄, -⟩ := h₄
        change sanityNil k c s₂ * (sanityNil k c s₁ * 1) =
          sanityNil k c s₄ * (sanityNil k c s₃ * 1)
        by_cases onPair : bot = [(c, -1), (c, -1)]
        · have count := congrArg List.length (s₁.bottom_eq.trans onPair)
          rw [left₁, gen₁, right₁] at count
          simp only [sanityNil, left₁, gen₁, left₂, gen₂, left₃, gen₃, left₄, gen₄]
          cases γ <;> cases δ <;> simp [Generator.bottom] at count ⊢
          · have allZero : Matrix.of ![![(0 : k), 0], 0] = 0 := by
              ext row col
              fin_cases row <;> fin_cases col <;> rfl
            simp only [allZero, ite_self]
          all_goals omega
        · simp [sanityNil, onPair])

/-- The value of the functor above on a single diagram, as a matrix. -/
def sanityNilMap (k : Type*) [CommRing k] (c : I)
    {x y : Word I} (d : DiagramCategory.mk x ⟶ DiagramCategory.mk y) :
    Matrix (Fin 2) (Fin 2) k :=
  (sanityNilFunctor k c).map d

/-- Vertical composition becomes matrix multiplication, the upper diagram on the left. -/
theorem sanityNilMap_comp (c : I) {x y z : Word I}
    (d : DiagramCategory.mk x ⟶ DiagramCategory.mk y)
    (e : DiagramCategory.mk y ⟶ DiagramCategory.mk z) :
    sanityNilMap k c (d ≫ e) = sanityNilMap k c e * sanityNilMap k c d :=
  (sanityNilFunctor k c).map_comp d e

/-- Identity diagrams go to the unit matrix. -/
theorem sanityNilMap_id (c : I) (x : Word I) :
    sanityNilMap k c (𝟙 (DiagramCategory.mk x)) = 1 :=
  (sanityNilFunctor k c).map_id (DiagramCategory.mk x)

/-- A diagram made of one slice has the matrix of that slice. -/
theorem sanityNilMap_hom (c : I) {x y : Word I} (piece : Slice x y) :
    sanityNilMap k c piece.hom = sanityNil k c piece :=
  mul_one _

/-- The matrix vanishes as soon as the bottom and the top of the diagram differ. -/
theorem sanityNilMap_eq_zero (c : I) {x y : Word I}
    (d : DiagramCategory.mk x ⟶ DiagramCategory.mk y) (differ : x ≠ y) :
    sanityNilMap k c d = 0 := by
  induction d using DiagramCategory.induction with
  | id v => exact (differ rfl).elim
  | @comp bot mid top e piece ih =>
    rw [sanityNilMap_comp]
    obtain same | moved := eq_or_ne bot mid
    · rw [sanityNilMap_hom, sanityNil,
        if_neg (fun both => differ (same.trans (both.1.trans both.2.symm))), zero_mul]
    · rw [ih moved, mul_zero]

/-- The linear extension, evaluated on one slice between the two strands. -/
theorem sanityNil_lin (c : I) (act : Word I → Word I)
    (spec : ∀ v, act v = [] ++ v ++ [])
    (piece : Slice [(c, -1), (c, -1)] [(c, -1), (c, -1)]) :
    linearValue (whisker [] [] act spec ⋙ sanityNilFunctor k c) (lin k piece.hom) =
      match piece.gen with
      | .crossing _ _ => !![0, 0; 1, 0]
      | .dot _ =>
        if piece.left = [] then
          !![0, -1; 0, 0]
        else
          !![0, 1; 0, 0]
      | _ => 0 := by
  have fixed : ∀ v, act v = v := fun v => (spec v).trans (List.append_nil _)
  refine (linearValue_single _ _ _).trans ?_
  refine (one_smul k _).trans ?_
  refine (congrArg (sanityNilMap k c (x := act _) (y := act _))
    (whisker_map_slice [] [] act spec piece)).trans ?_
  refine (sanityNilMap_hom c _).trans ?_
  exact if_pos ⟨fixed _, fixed _⟩

/-- The dots on the left and on the right strand have opposite nilpotent matrices. -/
theorem sanityNil_dot (c : I) (act : Word I → Word I)
    (spec : ∀ v, act v = [] ++ v ++ []) :
    linearValue (whisker [] [] act spec ⋙ sanityNilFunctor k c)
      (lin k
        (gBetween [] (.dot (c, -1)) [(c, -1)] : DiagramCategory.mk
          [(c, -1), (c, -1)] ⟶ DiagramCategory.mk [(c, -1), (c, -1)])) =
      !![0, -1; 0, 0] ∧
    linearValue (whisker [] [] act spec ⋙ sanityNilFunctor k c)
      (lin k
        (gBetween [(c, -1)] (.dot (c, -1)) [] : DiagramCategory.mk
          [(c, -1), (c, -1)] ⟶ DiagramCategory.mk [(c, -1), (c, -1)])) =
      !![0, 1; 0, 0] := by
  constructor
  · exact (sanityNil_lin c act spec _).trans (if_pos rfl)
  · exact (sanityNil_lin c act spec _).trans (if_neg (List.cons_ne_nil _ _))

/-- The crossing of the two strands, whose scalar is `1`, has the transposed matrix. -/
theorem sanityNil_crossing (prm : QParameters S k) (c : I)
    (act : Word I → Word I) (spec : ∀ v, act v = [] ++ v ++ []) :
    linearValue (whisker [] [] act spec ⋙ sanityNilFunctor k c)
      (heckeCrossing prm (-1) [] c c [] :
        LocalHom k [(c, -1), (c, -1)] [(c, -1), (c, -1)]) =
      !![0, 0; 1, 0] := by
  rw [heckeCrossing, (crossingScalar_values prm c c).1, one_smul]
  exact sanityNil_lin c act spec _

/-- The linear extension sends the identity of the two strands to the unit matrix. -/
theorem sanityNil_identity (c : I) (act : Word I → Word I)
    (spec : ∀ v, act v = [] ++ v ++ []) :
    linearValue (whisker [] [] act spec ⋙ sanityNilFunctor k c)
      (lin k (𝟙 (DiagramCategory.mk [(c, -1), (c, -1)]))) = 1 := by
  refine (linearValue_single _ _ _).trans ?_
  refine (one_smul k _).trans ?_
  exact (whisker [] [] act spec ⋙ sanityNilFunctor k c).map_id _

/-- The two dot slides and the vanishing square of the crossing, checked on matrices. -/
theorem sanityNil_matrices :
    (!![0, 1; 0, 0] * !![0, 0; 1, 0] -
          !![0, 0; 1, 0] * !![0, -1; 0, 0] - 1 :
        Matrix (Fin 2) (Fin 2) k) = 0 ∧
      (!![0, -1; 0, 0] * !![0, 0; 1, 0] -
            !![0, 0; 1, 0] * !![0, 1; 0, 0] + 1 :
          Matrix (Fin 2) (Fin 2) k) = 0 ∧
      (!![0, 0; 1, 0] * !![0, 0; 1, 0] :
          Matrix (Fin 2) (Fin 2) k) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext row col <;> fin_cases row <;> fin_cases col <;> simp

/-- Everything in the ideal of the quiver Hecke relations has the matrix zero, once it is
whiskered to a combination of diagrams on the two strands. -/
theorem sanityNil_eq_zero (prm : QParameters S k)
    {wt : X} {c : I} {x y : Word I} {ρ : LocalHom k x y}
    (mem : InIdeal D (fun _ {_ _} σ => QuiverHeckeRelation prm σ) wt ρ) :
    ∀ (lw rt : Word I) (act : Word I → Word I)
      (spec : ∀ v, act v = lw ++ v ++ rt),
      act x = [(c, -1), (c, -1)] →
      act y = [(c, -1), (c, -1)] →
        linearValue (whisker lw rt act spec ⋙ sanityNilFunctor k c) ρ = 0 := by
  induction mem with
  | rel holds =>
    intro lw rt act spec low high
    -- A relation on two strands leaves no room for further strands on either side.
    have fill : ∀ {sgn : ℤˣ} {a b : I},
        act [(a, sgn), (b, sgn)] = [(c, -1), (c, -1)] →
          lw = [] ∧ rt = [] ∧ a = c ∧ b = c ∧ sgn = -1 := by
      intro sgn a b fills
      have same := (spec _).symm.trans fills
      have count := congrArg List.length same
      simp at count
      obtain rfl : lw = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : rt = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp at same
      exact ⟨rfl, rfl, same.1.1, same.2.1, same.1.2⟩
    cases holds with
    | slideLeft sgn a b =>
      obtain ⟨rfl, rfl, rfl, agree, rfl⟩ := fill low
      subst agree
      have onMatrices := (sanityNil_matrices (k := k)).1
      refine Eq.trans ?_ onMatrices
      rw [map_sub, map_sub, linearValue_comp, linearValue_comp,
        crossingIdentity, dif_pos rfl]
      exact congrArg₂ (· - ·)
        (congrArg₂ (· - ·)
          (congrArg₂ (· * ·) (sanityNil_dot b act spec).2 (sanityNil_crossing prm b act spec))
          (congrArg₂ (· * ·) (sanityNil_crossing prm b act spec) (sanityNil_dot b act spec).1))
        (sanityNil_identity b act spec)
    | slideRight sgn a b =>
      obtain ⟨rfl, rfl, rfl, agree, rfl⟩ := fill low
      subst agree
      have onMatrices := (sanityNil_matrices (k := k)).2.1
      refine Eq.trans ?_ onMatrices
      rw [map_add, map_sub, linearValue_comp, linearValue_comp,
        crossingIdentity, dif_pos rfl]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· - ·)
          (congrArg₂ (· * ·) (sanityNil_dot b act spec).1 (sanityNil_crossing prm b act spec))
          (congrArg₂ (· * ·) (sanityNil_crossing prm b act spec) (sanityNil_dot b act spec).2))
        (sanityNil_identity b act spec)
    | quadratic sgn a b =>
      obtain ⟨rfl, rfl, rfl, agree, rfl⟩ := fill low
      subst agree
      have onMatrices := (sanityNil_matrices (k := k)).2.2
      refine Eq.trans ?_ onMatrices
      rw [prm.Q_self, polyDots, MvPolynomial.support_zero,
        Finset.sum_empty, sub_zero, linearValue_comp]
      exact congrArg₂ (· * ·)
        (sanityNil_crossing prm b act spec) (sanityNil_crossing prm b act spec)
    | braid | braidCorr =>
      have count := congrArg List.length ((spec _).symm.trans low)
      simp at count
      omega
  | zero => exact fun _ _ _ _ _ _ => map_zero _
  | add _ _ ih ih' =>
    intro lw rt act spec low high
    rw [map_add, ih lw rt act spec low high, ih' lw rt act spec low high, add_zero]
  | smul _ _ ih =>
    intro lw rt act spec low high
    rw [map_smul, ih lw rt act spec low high, smul_zero]
  | @compLeft _ bot mid top d σ _ ih =>
    intro lw rt act spec low high
    rw [linearValue_comp]
    obtain same | moved := eq_or_ne (act bot) (act mid)
    · rw [ih lw rt act spec (same.symm.trans low) high, zero_mul]
    · rw [linearValue_single]
      exact (congrArg (_ * ·)
        ((one_smul k _).trans
          (sanityNilMap_eq_zero c ((whisker lw rt act spec).map d) moved))).trans
        (mul_zero _)
  | @compRight _ bot mid top d σ _ ih =>
    intro lw rt act spec low high
    rw [linearValue_comp]
    obtain same | moved := eq_or_ne (act mid) (act top)
    · rw [ih lw rt act spec low (same.trans high), mul_zero]
    · rw [linearValue_single]
      exact (congrArg (· * _)
        ((one_smul k _).trans
          (sanityNilMap_eq_zero c ((whisker lw rt act spec).map d) moved))).trans
        (zero_mul _)
  | whiskerLeft _ _ ih | whiskerRight _ _ ih =>
    intro lw rt act spec low high
    refine Eq.trans (linearValue_whisker _ _ _ _ _ _) ?_
    rw [← Functor.assoc]
    rw [whisker_comp_whisker]
    exact ih _ _ _ _ low high

/-- Two strands of one colour survive the quiver Hecke relations: these hold for matrices, hence a
multiple of the identity lies in their ideal only if its coefficient is zero. -/
theorem quiverHecke_two_strands_faithful (prm : QParameters S k)
    (wt : X) (c : I) {r : k}
    (mem : InIdeal D (fun _ {_ _} σ => QuiverHeckeRelation prm σ) wt
      (r • lin k (𝟙 (DiagramCategory.mk [(c, -1), (c, -1)])))) :
    r = 0 := by
  have vanish := sanityNil_eq_zero prm mem [] []
    (fun v => [] ++ v ++ []) (fun _ => rfl) rfl rfl
  rw [map_smul, sanityNil_identity] at vanish
  have corner := congrFun (congrFun vanish 0) 0
  simpa using corner

end Relations

end KLR

end
