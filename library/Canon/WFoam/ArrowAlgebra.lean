import Canon.Lemmas.WFoam.StrandDiagram
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.KashiwaraVergne.Tder
import Canon.Lemmas.KashiwaraVergne.AssExtend
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The algebra of arrow diagrams on vertical strands

The algebra `𝒜ˢʷ(↑ₙ)` of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects
II*, Section 3.1: formal combinations of arrow diagrams on `n` vertical strands modulo the
TC, 4T and RI relations, multiplied by stacking and graded by the number of arrows. Its
graded completion `GradedCompletion (WFoamB.ArrowAlgebra.degreePart K n)` holds the values of
expansions; two families of elements of the completion are defined here, the trees of
Section 3.2 with their head above their tails and the wheels.

## Main definitions

* `WFoamB.ArrowAlgebra K n`: the algebra `𝒜ˢʷ(↑ₙ)`.
* `WFoamB.ArrowAlgebra.degreePart K n d`: its part of degree `d`.
* `WFoamB.ArrowAlgebra.upper`: the map `u` from `tder_n ⊕ a_n` to arrow diagrams.
* `WFoamB.ArrowAlgebra.wheelSum`: the map `ι` from cyclic words without one-letter words to
  sums of wheels.
* `WFoamB.ArrowAlgebra.wheelsOfTr`: the same map on all cyclic words.
-/

namespace WFoamB

variable {n : ℕ}

namespace StrandDiagram

/-- The diagram of the word `x_{w₀} x_{w₁} ⋯` with its heads on strand `j`: the arrow `p`
runs from strand `w_p` to strand `j`, the heads stand on strand `j` in the order of the
word, from the bottom to the top, and they stand above all the tails. -/
def tree (j : Fin n) (w : List (Fin n)) : StrandDiagram n :=
  ofWord fun m => ((List.range w.length).filter fun p => w[p]? = some m).map Sum.inl ++
    if m = j then (List.range w.length).map Sum.inr else []

/-- The orders of the heads in the iterated commutator
`[x₀, [x₁, … [x_{k-1}, x_k] … ]]`, each with its sign: expanding the brackets gives the
signed words listed here. -/
def combOrders (k : ℕ) : List (ℤ × List ℕ) :=
  (List.range k).foldr
    (fun p acc => acc.flatMap fun so => [(so.1, p :: so.2), (-so.1, so.2 ++ [p])]) [(1, [k])]

/-- The signed diagrams whose sum is the wheel of the cyclic word `x_{w₀} ⋯ x_{w_k}`. Take
the tree of the iterated commutator `[x_{w₀}, [ … [x_{w_{k-1}}, x_{w_k}] … ]]` with its heads
on the strand of the last letter: the terms are this tree with its heads immediately below
the tail of the last letter, and minus this tree with its heads immediately above that
tail. The other tails stand below. -/
def wheelTerms (w : List (Fin n)) : List (ℤ × StrandDiagram n) :=
  match w.getLast? with
  | none => []
  | some l =>
    (combOrders (w.length - 1)).flatMap fun so =>
      [(so.1, ofWord fun m =>
          ((List.range (w.length - 1)).filter fun p => w[p]? = some m).map Sum.inl ++
            if m = l then so.2.map Sum.inr ++ [Sum.inl (w.length - 1)] else []),
        ((-1) * so.1, ofWord fun m =>
          ((List.range (w.length - 1)).filter fun p => w[p]? = some m).map Sum.inl ++
            if m = l then Sum.inl (w.length - 1) :: so.2.map Sum.inr else [])]

/-- The two diagrams of a TC relation, with their signs: the tail of the arrow `a` placed
immediately below, respectively immediately above, the tail of the arrow `b`. -/
def tcTerms (D : StrandDiagram n) (a b : ℕ) : List (ℤ × StrandDiagram n) :=
  [(1, D.reattach (Sum.inl a) (Sum.inl b) true),
    ((-1), D.reattach (Sum.inl a) (Sum.inl b) false)]

/-- The two diagrams of an RI relation, with their signs: the head of the arrow `a` placed
immediately below, respectively immediately above, its own tail. -/
def riTerms (D : StrandDiagram n) (a : ℕ) : List (ℤ × StrandDiagram n) :=
  [(1, D.reattach (Sum.inr a) (Sum.inl a) true),
    ((-1), D.reattach (Sum.inr a) (Sum.inl a) false)]

/-- The four diagrams of a 4T relation, with their signs: the head of the arrow `a` placed
immediately below and immediately above the tail of the arrow `b`, then immediately below and
immediately above the head of `b`. With `a` running from strand `i` and `b` from strand `j`
to strand `k`, the signed sum is `[a_ij, a_jk] + [a_ik, a_jk]`. -/
def fourTTerms (D : StrandDiagram n) (a b : ℕ) : List (ℤ × StrandDiagram n) :=
  [(1, D.reattach (Sum.inr a) (Sum.inl b) true),
    ((-1), D.reattach (Sum.inr a) (Sum.inl b) false),
    (1, D.reattach (Sum.inr a) (Sum.inr b) true),
    ((-1), D.reattach (Sum.inr a) (Sum.inr b) false)]

end StrandDiagram

instance (n : ℕ) : Monoid (StrandDiagram n) where
  mul := StrandDiagram.stack
  one := StrandDiagram.empty n
  mul_assoc := StrandDiagram.stack_assoc
  one_mul := StrandDiagram.empty_stack
  mul_one := StrandDiagram.stack_empty

variable (K : Type*) [Field K]

/-- The formal combination of diagrams with the listed integer coefficients. -/
noncomputable def formalSum (ts : List (ℤ × StrandDiagram n)) :
    MonoidAlgebra K (StrandDiagram n) :=
  (ts.map fun t => MonoidAlgebra.single t.2 (t.1 : K)).sum

/-- The relations among formal combinations of arrow diagrams on `n` strands: two diagrams
that differ by a renumbering of their arrows are equal; TC, two neighbouring tails may be
exchanged; RI, the head of an arrow may be moved across its own neighbouring tail; 4T. -/
def arrowRelations (n : ℕ) : Set (MonoidAlgebra K (StrandDiagram n)) :=
  {r | ∃ (D D' : StrandDiagram n) (σ : ℕ → ℕ), D'.1 = ArrowWord.rename σ D.1 ∧
      r = MonoidAlgebra.single D 1 - MonoidAlgebra.single D' 1} ∪
    {r | ∃ (D : StrandDiagram n) (a b : ℕ), a ∈ Finset.range D.degree ∧
      b ∈ Finset.range D.degree ∧ a ≠ b ∧
      (r = formalSum K (D.tcTerms a b) ∨ r = formalSum K (D.fourTTerms a b))} ∪
    {r | ∃ (D : StrandDiagram n) (a : ℕ), a ∈ Finset.range D.degree ∧
      r = formalSum K (D.riTerms a)}

noncomputable section

/-- The algebra `𝒜ˢʷ(↑ₙ)` of **arrow diagrams on `n` vertical strands**: formal combinations
of arrow diagrams, multiplied by stacking (the product `x * y` has `y` on top of `x`), modulo
the relations TC (two neighbouring tails commute), 4T
(`[a_ij, a_jk] + [a_ik, a_jk] = 0`, for an arrow from a strand `i` whose head stands next to
an end of an arrow from `j` to `k`) and RI (an arrow whose two ends are neighbours may be
reversed). The relations are applied anywhere in a diagram, all other arrows staying fixed.

See more: bar-natan-dancso-w-knotted-ii p.16
See more: bar-natan-dancso-w-knotted-ii p.17
Convention: coefficients in a field K; diagrams that differ by renumbering their arrows are identified; in a product the left factor lies below the right one; RI says that a short arrow equals its reverse (all one-wheels vanish), so short arrows are not zero. -/
def ArrowAlgebra (n : ℕ) : Type _ :=
  MonoidAlgebra K (StrandDiagram n) ⧸ (TwoSidedIdeal.span (arrowRelations K n)).asIdeal
deriving Ring, Algebra K

end

namespace ArrowAlgebra

/-- The quotient map from formal combinations of arrow diagrams onto the algebra of arrow
diagrams. -/
noncomputable def mk (n : ℕ) : MonoidAlgebra K (StrandDiagram n) →ₐ[K] ArrowAlgebra K n :=
  Ideal.Quotient.mkₐ K (TwoSidedIdeal.span (arrowRelations K n)).asIdeal

/-- The class of an arrow diagram in the algebra of arrow diagrams. -/
noncomputable def of (D : StrandDiagram n) : ArrowAlgebra K n :=
  mk K n (MonoidAlgebra.single D 1)

/-- The part of degree `d` of the algebra of arrow diagrams on `n` strands: the span of the
classes of the diagrams with exactly `d` arrows.

See more: bar-natan-dancso-w-knotted-ii p.16 -/
noncomputable def degreePart (n d : ℕ) : Submodule K (ArrowAlgebra K n) :=
  Submodule.span K {x | ∃ D : StrandDiagram n, D.degree = d ∧ x = of K D}

/-- The class of a stack of two diagrams is the product of their classes. -/
theorem of_mul (D E : StrandDiagram n) : of K (D * E) = of K D * of K E := by
  unfold of
  rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one]

instance (n : ℕ) : SetLike.GradedMonoid (degreePart K n) where
  one_mem := Submodule.subset_span ⟨1, StrandDiagram.degree_empty n, rfl⟩
  mul_mem := by
    intro i j x y hx hy
    have h : degreePart K n i * degreePart K n j ≤ degreePart K n (i + j) := by
      unfold degreePart
      rw [Submodule.span_mul_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨D, hD, rfl⟩, _, ⟨E, hE, rfl⟩, rfl⟩
      exact ⟨D * E, by rw [← hD, ← hE]; exact StrandDiagram.degree_stack D E, (of_mul K D E).symm⟩
    exact h (Submodule.mul_mem_mul hx hy)

/-- The class of a diagram as an element of the part of degree `d`; it is zero when the
diagram does not have exactly `d` arrows. -/
noncomputable def homogeneous (d : ℕ) (D : StrandDiagram n) : degreePart K n d :=
  if h : D.degree = d then ⟨of K D, Submodule.subset_span ⟨D, by omega, rfl⟩⟩ else 0

variable {K}

/-- The map `u : tder_n ⊕ a_n → 𝒜ˢʷ(↑ₙ)` of the proofs of Theorem 4.8 (`n = 2`) and of
Lemma 4.28 of the source, which plants the head of every tree above all the tails of that tree:
it is the upper map of Section 3.2 followed by the quotient by RI, with values in the completed
algebra of arrow diagrams. The argument is a pair of a tangential derivation `D`, with its tuple
`(a₁, …, aₙ)` of Lie series in `x₁, …, xₙ`, and of scalars `α ∈ a_n = Kⁿ`; the pair stands for
the tuple of Lie series `(a_j + α_j x_j)_j`. The `j`-th series is a sum of trees with their head
on strand `j` and a tail on strand `i` for each letter `x_i`; the term `α_j x_j` is a multiple of
the short arrow on strand `j`. A tree is given by its expansion into arrow diagrams (the relation
STU: a trivalent vertex is a commutator of Lie words): each word `x_{i₁} ⋯ x_{i_k}` of the `j`-th
series becomes the diagram with arrows from the strands `i₁, …, i_k` to strand `j` whose
heads stand on strand `j` in the order of the word, above all the tails.

See more: bar-natan-dancso-w-knotted-ii p.44
See more: bar-natan-dancso-w-knotted-ii p.24
See more: bar-natan-dancso-w-knotted-ii p.53
Convention: the u of p.44 (n = 2) and of Lemma 4.28 (any n), into 𝒜ˢʷ(↑ₙ) as there (RI holds), completed for series; a_n = Kⁿ; the tuple of (D, α) is a_j + α_j x_j, KV.tder normalising D's; words read upwards on the head strand: by STU [p, q] is p below q minus q below p. -/
noncomputable def upper (D : KV.tder K n) (α : Fin n → K) :
    GradedCompletion (degreePart K n) :=
  GradedCompletion.mk _ fun d => ∑ j : Fin n, ∑ w : Fin d → Fin n,
    KV.Ass.coeff (List.ofFn w) ((D : Fin n → KV.Ass K (Fin n)) j + α j • KV.Ass.gen j) •
      homogeneous K d (StrandDiagram.tree j (List.ofFn w))

variable [CharZero K]

/-- The sum of the wheels of the words of a noncommutative series in `x₁, …, xₙ`, in the
completed algebra of arrow diagrams on `n` strands, over a field of characteristic zero: a
word `w` of `k` letters with coefficient `c` contributes `c / k` times the wheel cut at the
last letter of each of the `k` rotations of `w`. Hence the wheel cut at the last letter of
`w` gets the mean of the coefficients of the `k` rotations of `w`, and the sum only depends
on the series up to rotation of words. The empty word has no wheel. -/
noncomputable def wheelSeries : KV.Ass K (Fin n) →ₗ[K] GradedCompletion (degreePart K n) :=
  (GradedCompletion.equivPi (degreePart K n)).symm.toLinearMap ∘ₗ LinearMap.pi fun d =>
    ∑ w : Fin d → Fin n,
      ((d : K)⁻¹ • ∑ r ∈ Finset.range d, KV.Ass.coeff ((List.ofFn w).rotate r)).smulRight
        ((StrandDiagram.wheelTerms (List.ofFn w)).map fun t =>
          (t.1 : K) • homogeneous K d t.2).sum

/-- The sum of the wheels of a series vanishes on the constants and on the commutators: it
only depends on the class of the series in the space of cyclic words. -/
theorem trKer_le_ker_wheelSeries :
    KV.trKer K (Fin n) ≤ LinearMap.ker (wheelSeries (K := K) (n := n)) := by
  intro x hx
  rw [LinearMap.mem_ker]
  unfold wheelSeries
  rw [LinearMap.comp_apply]
  have h0 : (LinearMap.pi fun d =>
      ∑ w : Fin d → Fin n,
        ((d : K)⁻¹ • ∑ r ∈ Finset.range d, KV.Ass.coeff ((List.ofFn w).rotate r)).smulRight
          ((StrandDiagram.wheelTerms (List.ofFn w)).map fun t =>
            (t.1 : K) • homogeneous K d t.2).sum) x = 0 := by
    funext d
    rw [LinearMap.pi_apply, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hw : List.ofFn w ≠ [] := by
        intro h
        have h2 := congrArg List.length h
        rw [List.length_ofFn, List.length_nil] at h2
        omega
      have h1 := KV.sum_coeff_rotate_eq_zero_of_mem_trKer hx hw
      rw [List.length_ofFn] at h1
      rw [h1, smul_zero, zero_smul]
  rw [h0, map_zero]

/-- The sums of wheels of the cyclic words: the linear map on `tr_n` induced by
`wheelSeries`. It is `ι` after the projection of `tr_n` onto `trˢ_n`. -/
noncomputable def wheelsOfTr : KV.tr K (Fin n) →ₗ[K] GradedCompletion (degreePart K n) :=
  (KV.trKer K (Fin n)).liftQ wheelSeries trKer_le_ker_wheelSeries

omit [CharZero K] in
/-- The wheel with one spoke on strand `k` vanishes by RI: its two diagrams are the short
arrow with its head below its tail and the one with its head above. -/
theorem sum_wheelTerms_singleton (k : Fin n) :
    ((StrandDiagram.wheelTerms [k]).map fun t => (t.1 : K) • homogeneous K 1 t.2).sum = 0 := by
  let A : Fin n → List (ℕ ⊕ ℕ) := fun m => if m = k then [Sum.inr 0, Sum.inl 0] else []
  let B : Fin n → List (ℕ ⊕ ℕ) := fun m => if m = k then [Sum.inl 0, Sum.inr 0] else []
  have hends : ∀ l : List (ℕ ⊕ ℕ),
      ArrowWord.ends (fun m : Fin n => if m = k then l else []) = l := by
    intro l
    have h : ∀ L : List (Fin n), L.Nodup →
        L.flatMap (fun m : Fin n => if m = k then l else []) = if k ∈ L then l else [] := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
        intro hL
        rw [List.nodup_cons] at hL
        rw [List.flatMap_cons, ih hL.2]
        by_cases ha : a = k
        · subst ha
          simp [hL.1]
        · simp [ha, Ne.symm ha]
    exact (h _ (List.nodup_finRange n)).trans (if_pos (List.mem_finRange k))
  have hA := ArrowWord.isValid_of_perm (w := A) (d := 1) (by rw [hends]; decide)
  have hB := ArrowWord.isValid_of_perm (w := B) (d := 1) (by rw [hends]; decide)
  have dA : (StrandDiagram.ofWord A).degree = 1 := by
    rw [StrandDiagram.degree, StrandDiagram.ofWord_val hA.2, hA.1]
  have dB : (StrandDiagram.ofWord B).degree = 1 := by
    rw [StrandDiagram.degree, StrandDiagram.ofWord_val hB.2, hB.1]
  have hw : StrandDiagram.wheelTerms [k] =
      [(1, StrandDiagram.ofWord A), (-1, StrandDiagram.ofWord B)] := by
    simp [StrandDiagram.wheelTerms, StrandDiagram.combOrders, A, B]
  have hri : (StrandDiagram.ofWord B).riTerms 0 =
      [(1, StrandDiagram.ofWord A), (-1, StrandDiagram.ofWord B)] := by
    unfold StrandDiagram.riTerms StrandDiagram.reattach
    rw [StrandDiagram.ofWord_val hB.2]
    congr 2
    · congr 1
      funext m
      by_cases h : m = k <;> simp [A, B, h]
    · congr 2
      funext m
      by_cases h : m = k <;> simp [B, h]
  have h0 : mk K n (formalSum K ((StrandDiagram.ofWord B).riTerms 0)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.subset_span
      (Or.inr ⟨_, 0, by rw [dB]; decide, rfl⟩))
  rw [hri] at h0
  refine Subtype.ext ?_
  rw [hw]
  simp only [formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    map_add, Submodule.coe_add, Submodule.coe_smul, homogeneous, dA, dB, dite_true,
    ZeroMemClass.coe_zero] at h0 ⊢
  rw [of, of, ← map_smul, ← map_smul, MonoidAlgebra.smul_single', MonoidAlgebra.smul_single',
    mul_one, mul_one]
  exact h0

/-- The wheels with one spoke vanish, so the sums of wheels kill the part of degree one. -/
theorem degreePart_one_le_ker_wheelsOfTr :
    KV.tr.degreePart K (Fin n) 1 ≤ LinearMap.ker (wheelsOfTr (K := K) (n := n)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨k, rfl⟩ := List.length_eq_one_iff.1 hw
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  change wheelSeries (KV.Ass.gen k) = 0
  unfold wheelSeries
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff]
  funext d
  rw [LinearMap.pi_apply, LinearMap.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [LinearMap.smulRight_apply]
  by_cases hd : d = 1
  · subst hd
    rw [show List.ofFn v = [v 0] by simp, sum_wheelTerms_singleton, smul_zero]
  · rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero, zero_smul]
    intro r _
    rw [KV.Ass.coeff_gen, if_neg]
    intro h
    have h2 := congrArg List.length h
    rw [List.length_rotate, List.length_ofFn, List.length_singleton] at h2
    exact hd h2

/-- The inclusion `ι : trˢ_n → 𝒫ˢʷ ⊂ 𝒜ˢʷ(↑ₙ)` of Remark 3.20 of the source, in
characteristic zero, on `trˢ_n`, the quotient of `tr_n` by its
part of degree one: a series of cyclic words in `x₁, …, xₙ` goes to the corresponding sum
of wheels in the completed algebra, where the wheels with one spoke vanish by RI. The wheel
of the cyclic word `x_{i₁} ⋯ x_{i_k}` is the oriented cycle of `k` arrows with `k` incoming
spokes whose tails stand on the strands `i₁, …, i_k`; the word is read against the direction
of the arrows of the cycle. The wheel is expanded into arrow diagrams (the relation STU) at
a spoke: cut at its last letter, it is the tree of
`[x_{i₁}, [ … [x_{i_{k-1}}, x_{i_k}] … ]]` with its head just below the tail of its last
letter, minus the same tree with its head just above that tail. The class of a word `w`
goes to the mean of the wheels cut at the last letters of the `k` rotations of `w`; this
vanishes on constants, commutators and one-letter words, so the map is defined on `trˢ_n`.

See more: bar-natan-dancso-w-knotted-ii p.24
See more: bar-natan-dancso-w-knotted-ii p.44
Convention: char K = 0; ι : trˢ_n → 𝒫ˢʷ of Remark 3.20 (p.44 reads b ∈ trˢ₂ so), trˢ_n = tr_n modulo its degree-one part; values in the completed 𝒜ˢʷ(↑ₙ) ⊃ 𝒫ˢʷ; a word of k letters goes to the mean of its wheel's STU expansions at the k spokes, signed as in part I, 3.15 (w₁ = D_L−D_R). -/
noncomputable def wheelSum :
    (KV.tr K (Fin n) ⧸ KV.tr.degreePart K (Fin n) 1) →ₗ[K] GradedCompletion (degreePart K n) :=
  (KV.tr.degreePart K (Fin n) 1).liftQ wheelsOfTr degreePart_one_le_ker_wheelsOfTr

/-- On the class of a cyclic word, `ι` is the sum of its wheels. -/
@[simp]
theorem wheelSum_mk (b : KV.tr K (Fin n)) :
    wheelSum (Submodule.Quotient.mk b) = wheelsOfTr b :=
  rfl

end ArrowAlgebra

end WFoamB
