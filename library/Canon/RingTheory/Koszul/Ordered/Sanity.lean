import Canon.RingTheory.Koszul.Ordered
import Canon.RingTheory.Koszul.Endomorphism.Sanity
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.Powerset

/-!
# Tests for the Koszul complexes over an ordered index set

The tests read the two complexes of `AddMonoid.End.koszulComplexes` by coordinates.

* The sign `ε(S, T)` is `(-1)^(m-1)` for the `m`-th element of `T`.
* The cohomological complex: the component `M_S → M_T` of the differential is `ε(S, T) f_j` for
  `T = S ∪ {j}` and zero when `S ⊄ T`; the term of degree `0` is `M`, the first map is
  `x ↦ (f_i x)_i` and its kernel is the joint kernel of the `f_i`; for two endomorphisms the
  second map is `(a, b) ↦ f_0 b - f_1 a`, and the two maps compose to zero exactly when the
  endomorphisms commute; for the derivative of `ℤ[X]` it is the de Rham complex; for infinitely
  many endomorphisms the first map has infinitely many non-zero coordinates, so the terms are
  products and not direct sums.
* The homological complex: the component `M_T → M_S` is the same `ε(S, T) f_j`, and the map from
  degree `1` to degree `0` is `(x_i)_i ↦ ∑_i f_i x_i`.
* For a finite index set the terms of the two complexes agree, and vanish above the number of
  elements of the index set; the two complexes are isomorphic up to a shift, by the maps that
  take the copy of `M` labelled by a subset to the copy labelled by its complement.
* For `I = {0 < ⋯ < d - 1}` the cohomological complex has the differential
  `Module.End.koszulDifferential` of the Koszul
  complex on `⋀^p ℤᵈ ⊗ M`, read in the basis of ordered wedges.
-/

noncomputable section

open CategoryTheory

universe u v

namespace AddMonoid.End.KoszulOrderedSanity

variable {M : Type u} [AddCommGroup M] {I : Type v} [LinearOrder I]

/-! ### The signs -/

/-- The sign of a finite set `T = {j_1 < ⋯ < j_{k+1}}` and its `m`-th element is `(-1)^(m-1)`;
here the elements are numbered from `0`, so the sign of the element of number `m` is
`(-1)^m`. -/
theorem koszulSign_orderEmbOfFin (T : Finset I) {k : ℕ} (h : T.card = k + 1) (m : Fin (k + 1)) :
    koszulSign T (T.orderEmbOfFin h m) = (-1) ^ (m : ℕ) := by
  have e : T.filter (· < T.orderEmbOfFin h m) =
      (Finset.Iio m).map (T.orderEmbOfFin h).toEmbedding := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨ht, hlt⟩
      obtain ⟨a, rfl⟩ : ∃ a, T.orderEmbOfFin h a = t := by
        have := Finset.range_orderEmbOfFin T h
        exact (Set.ext_iff.1 this t).2 ht
      exact ⟨a, (T.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem T h a, (T.orderEmbOfFin h).lt_iff_lt.2 ha⟩
  rw [koszulSign, e, Finset.card_map, Fin.card_Iio]

/-- The signs of the three elements of `{0 < 1 < 2}` are `1`, `-1`, `1`. -/
theorem koszulSign_three :
    koszulSign ({0, 1, 2} : Finset ℕ) 0 = 1 ∧ koszulSign ({0, 1, 2} : Finset ℕ) 1 = -1 ∧
      koszulSign ({0, 1, 2} : Finset ℕ) 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- The signs of the two elements of `{0 < 1}` are `1`, `-1`. -/
theorem koszulSign_two :
    koszulSign ({0, 1} : Finset ℕ) 0 = 1 ∧ koszulSign ({0, 1} : Finset ℕ) 1 = -1 :=
  ⟨rfl, rfl⟩

/-- The sign of `T = S ∪ {j}` and `j` counts the elements of `S` below `j`. -/
theorem koszulSign_insert (S : Finset I) (j : I) :
    koszulSign (insert j S) j = (-1) ^ (S.filter (· < j)).card := by
  rw [koszulSign, Finset.filter_insert, if_neg (lt_irrefl j)]

/-- The sign of a set with one element and this element is `1`. -/
theorem koszulSign_singleton (i : I) : koszulSign ({i} : Finset I) i = 1 := by
  rw [koszulSign, Finset.filter_singleton, if_neg (lt_irrefl i), Finset.card_empty, pow_zero]

/-! ### The differentials by coordinates -/

variable (f : I → AddMonoid.End M) (hf : Pairwise fun i j => Commute (f i) (f j))

/-- A `k`-element subset `S` with a further element `j`. -/
def insertIdx {k : ℕ} (S : {S : Finset I // S.card = k}) (j : I) (hj : j ∉ S.1) :
    {T : Finset I // T.card = k + 1} :=
  ⟨insert j S.1, by rw [Finset.card_insert_of_notMem hj, S.2]⟩

/-- A `(k + 1)`-element subset `T` without its element `j`. -/
def eraseIdx {k : ℕ} (T : {T : Finset I // T.card = k + 1}) (j : I) (hj : j ∈ T.1) :
    {S : Finset I // S.card = k} :=
  ⟨T.1.erase j, by rw [Finset.card_erase_of_mem hj, T.2, Nat.add_sub_cancel]⟩

/-- The differential of the cohomological complex from degree `k` to degree `k + 1`, as a map
from the families over the `k`-element subsets to the families over the `(k + 1)`-element
subsets. -/
def cochainD (k : ℕ) :
    ({S : Finset I // S.card = k} → M) →+ ({T : Finset I // T.card = k + 1} → M) :=
  ((koszulComplexes f hf).1.d k (k + 1)).hom

/-- The differential of the homological complex from degree `k + 1` to degree `k`, as a map
from the finitely supported families over the `(k + 1)`-element subsets to those over the
`k`-element subsets. -/
def chainD (k : ℕ) :
    ({T : Finset I // T.card = k + 1} →₀ M) →+ ({S : Finset I // S.card = k} →₀ M) :=
  ((koszulComplexes f hf).2.d (k + 1) k).hom

/-- The differential of the cohomological complex is `koszulCochainMap`. -/
theorem cochainD_eq (k : ℕ) : cochainD f hf k = koszulCochainMap f k := by
  simp only [cochainD, koszulComplexes, CochainComplex.of_d]
  rfl

/-- The differential of the homological complex is `koszulChainMap`. -/
theorem chainD_eq (k : ℕ) : chainD f hf k = koszulChainMap f k := by
  simp only [chainD, koszulComplexes, ChainComplex.of_d]
  rfl

/-- The differential `koszulCochainMap` by coordinates: the `T`-th coordinate of the image of
`x` is `∑_{j ∈ T} ε(T ∖ {j}, T) f_j (x_{T ∖ {j}})`. -/
theorem koszulCochainMap_apply {k : ℕ} (x : {S : Finset I // S.card = k} → M)
    (T : {T : Finset I // T.card = k + 1}) :
    koszulCochainMap f k x T = ∑ j ∈ T.1,
      koszulSign T.1 j • f j (if h : (T.1.erase j).card = k then x ⟨T.1.erase j, h⟩ else 0) := by
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos (by rw [Finset.card_erase_of_mem j.2, T.2, Nat.add_sub_cancel])]

/-- The differential of the cohomological complex by coordinates: the `T`-th coordinate of
`d x` is `∑_{j ∈ T} ε(T ∖ {j}, T) f_j (x_{T ∖ {j}})`. -/
theorem cochainD_apply {k : ℕ} (x : {S : Finset I // S.card = k} → M)
    (T : {T : Finset I // T.card = k + 1}) :
    cochainD f hf k x T = ∑ j ∈ T.1,
      koszulSign T.1 j • f j (if h : (T.1.erase j).card = k then x ⟨T.1.erase j, h⟩ else 0) := by
  rw [cochainD_eq]
  exact koszulCochainMap_apply f x T

/-- The differential `koszulChainMap` on the copy of `M` labelled by `T`: an element `y` goes
to the sum of the `ε(T ∖ {j}, T) f_j y` in the copies labelled by the `T ∖ {j}`. -/
theorem koszulChainMap_single {k : ℕ} (T : {T : Finset I // T.card = k + 1}) (y : M) :
    koszulChainMap f k (Finsupp.single T y) =
      ∑ j ∈ T.1.attach, Finsupp.single (eraseIdx T j j.2) (koszulSign T.1 j • f j y) :=
  Finsupp.liftAddHom_apply_single _ T y

/-- The differential of the homological complex on the copy of `M` labelled by `T`: an element
`y` goes to the sum of the `ε(T ∖ {j}, T) f_j y` in the copies labelled by the `T ∖ {j}`. -/
theorem chainD_single {k : ℕ} (T : {T : Finset I // T.card = k + 1}) (y : M) :
    chainD f hf k (Finsupp.single T y) =
      ∑ j ∈ T.1.attach, Finsupp.single (eraseIdx T j j.2) (koszulSign T.1 j • f j y) := by
  rw [chainD_eq]
  exact koszulChainMap_single f T y

/-! ### The cohomological complex -/

/-- The component `M_S → M_T` of the differential of the cohomological complex for
`T = S ∪ {j}`, `j ∉ S`: it is `ε(S, T) f_j`. -/
theorem cochainD_single_insert {k : ℕ} (S : {S : Finset I // S.card = k}) (j : I)
    (hj : j ∉ S.1) (y : M) :
    cochainD f hf k (Pi.single S y) (insertIdx S j hj) = koszulSign (insert j S.1) j • f j y := by
  have hT : (insertIdx S j hj).1 = insert j S.1 := rfl
  have he : (⟨(insert j S.1).erase j, by rw [Finset.erase_insert hj, S.2]⟩ :
      {S : Finset I // S.card = k}) = S := Subtype.ext (Finset.erase_insert hj)
  rw [cochainD_apply, hT, Finset.sum_eq_single j]
  · rw [dif_pos (by rw [Finset.erase_insert hj, S.2]), he, Pi.single_eq_same]
  · intro i hi hij
    have hiS : i ∈ S.1 := (Finset.mem_insert.1 hi).resolve_left hij
    split_ifs with h
    · rw [Pi.single_eq_of_ne, map_zero, smul_zero]
      intro heq
      have : (insert j S.1).erase i = S.1 := congrArg Subtype.val heq
      exact Finset.notMem_erase i _ (this ▸ hiS)
    · rw [map_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self j S.1) h

/-- The differential of the cohomological complex has no component `M_S → M_T` when
`S ⊄ T`. -/
theorem cochainD_single_of_not_subset {k : ℕ} (S : {S : Finset I // S.card = k})
    (T : {T : Finset I // T.card = k + 1}) (hST : ¬ S.1 ⊆ T.1) (y : M) :
    cochainD f hf k (Pi.single S y) T = 0 := by
  rw [cochainD_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [Pi.single_eq_of_ne, map_zero, smul_zero]
    intro heq
    have : T.1.erase j = S.1 := congrArg Subtype.val heq
    exact hST (this ▸ Finset.erase_subset j T.1)
  · rw [map_zero, smul_zero]

/-- The term of degree `0` of the cohomological complex is `M`: the only subset with no element
is the empty one. -/
def cochainZeroEquiv : (koszulComplexes f hf).1.X 0 ≃+ M where
  toFun x := x ⟨∅, Finset.card_empty⟩
  invFun y := fun _ => y
  left_inv x := funext fun S => congrArg x (Subtype.ext (Finset.card_eq_zero.1 S.2).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The first differential `koszulCochainMap f 0` is `x ↦ (f_i x)_{i ∈ I}`. -/
theorem koszulCochainMap_zero_apply (x : {S : Finset I // S.card = 0} → M) (i : I) :
    koszulCochainMap f 0 x ⟨{i}, Finset.card_singleton i⟩ = f i (x ⟨∅, Finset.card_empty⟩) := by
  refine (koszulCochainMap_apply f x ⟨{i}, Finset.card_singleton i⟩).trans ?_
  rw [Finset.sum_singleton, koszulSign_singleton, one_smul,
    dif_pos (by rw [Finset.erase_singleton, Finset.card_empty])]
  exact congrArg (fun S => f i (x S)) (Subtype.ext (Finset.erase_singleton i))

/-- The first map of the cohomological complex is `x ↦ (f_i x)_{i ∈ I}`. -/
theorem cochainD_zero (x : M) (i : I) :
    cochainD f hf 0 ((cochainZeroEquiv f hf).symm x) ⟨{i}, Finset.card_singleton i⟩ = f i x := by
  rw [cochainD_eq]
  exact koszulCochainMap_zero_apply f _ i

/-- The kernel of the first map, the zeroth cohomology of the cohomological complex, is the
joint kernel of the `f_i`. -/
theorem cochainD_zero_eq_zero_iff (x : M) :
    cochainD f hf 0 ((cochainZeroEquiv f hf).symm x) = 0 ↔ ∀ i, f i x = 0 := by
  constructor
  · intro h i
    rw [← cochainD_zero f hf x i, h]
    rfl
  · intro h
    funext T
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 T.2
    obtain rfl : T = ⟨{i}, Finset.card_singleton i⟩ := Subtype.ext hi
    rw [cochainD_zero, h i]
    rfl

/-- For two endomorphisms the second differential is `(a, b) ↦ f_0 b - f_1 a`, where `a` is the
coordinate of `{0}` and `b` the one of `{1}`. -/
theorem koszulCochainMap_one_two (g : Fin 2 → AddMonoid.End M)
    (x : {S : Finset (Fin 2) // S.card = 1} → M) :
    koszulCochainMap g 1 x ⟨{0, 1}, rfl⟩ = g 0 (x ⟨{1}, rfl⟩) - g 1 (x ⟨{0}, rfl⟩) := by
  refine (koszulCochainMap_apply g x ⟨{0, 1}, rfl⟩).trans ?_
  have h0 : koszulSign ({0, 1} : Finset (Fin 2)) 0 = 1 := rfl
  have h1 : koszulSign ({0, 1} : Finset (Fin 2)) 1 = -1 := rfl
  have e0 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := rfl
  have e1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := rfl
  rw [Finset.sum_pair (by decide), h0, h1, one_smul, neg_one_smul, ← sub_eq_add_neg]
  simp only [e0, e1, Finset.card_singleton, dite_true]

/-- For two endomorphisms the cohomological complex is `M → M ⊕ M → M`, and its second map is
`(a, b) ↦ f_0 b - f_1 a`, where `a` is the coordinate of `{0}` and `b` the one of `{1}`. -/
theorem cochainD_one_two (g : Fin 2 → AddMonoid.End M)
    (hg : Pairwise fun i j => Commute (g i) (g j)) (x : {S : Finset (Fin 2) // S.card = 1} → M) :
    cochainD g hg 1 x ⟨{0, 1}, rfl⟩ = g 0 (x ⟨{1}, rfl⟩) - g 1 (x ⟨{0}, rfl⟩) := by
  rw [cochainD_eq]
  exact koszulCochainMap_one_two g x

/-- Commutation is exactly what the complex needs: for two endomorphisms the two first
differentials compose to zero if and only if the endomorphisms commute. -/
theorem koszulCochainMap_comp_eq_zero_iff (g : Fin 2 → AddMonoid.End M) :
    (∀ x, koszulCochainMap g 1 (koszulCochainMap g 0 x) = 0) ↔ Commute (g 0) (g 1) := by
  have key : ∀ x : {S : Finset (Fin 2) // S.card = 0} → M,
      koszulCochainMap g 1 (koszulCochainMap g 0 x) ⟨{0, 1}, rfl⟩ =
        g 0 (g 1 (x ⟨∅, rfl⟩)) - g 1 (g 0 (x ⟨∅, rfl⟩)) := by
    intro x
    have a1 : koszulCochainMap g 0 x ⟨{1}, rfl⟩ = g 1 (x ⟨∅, rfl⟩) :=
      koszulCochainMap_zero_apply g x 1
    have a0 : koszulCochainMap g 0 x ⟨{0}, rfl⟩ = g 0 (x ⟨∅, rfl⟩) :=
      koszulCochainMap_zero_apply g x 0
    rw [koszulCochainMap_one_two, a0, a1]
  constructor
  · intro h
    refine AddMonoidHom.ext fun y => ?_
    exact sub_eq_zero.1 ((key fun _ => y).symm.trans (congrFun (h fun _ => y) _))
  · intro h x
    funext T
    obtain rfl : T = ⟨{0, 1}, rfl⟩ := Subtype.ext (Finset.eq_univ_of_card T.1 T.2)
    exact (key x).trans (sub_eq_zero.2 (DFunLike.congr_fun h.eq (x ⟨∅, rfl⟩)))

/-! ### Infinitely many endomorphisms -/

/-- The multiplications by `1, 2, 3, …` on `ℤ`: an infinite family of commuting
endomorphisms, indexed by `ℕ`. -/
def intScalars (i : ℕ) : AddMonoid.End ℤ := AddMonoidHom.mulLeft ((i : ℤ) + 1)

/-- The multiplications by integers commute. -/
theorem intScalars_commute : Pairwise fun i j => Commute (intScalars i) (intScalars j) :=
  fun i j _ => (AddMonoidHom.ext fun x => mul_left_comm ((i : ℤ) + 1) ((j : ℤ) + 1) x :
    intScalars i * intScalars j = intScalars j * intScalars i)

/-- The first map of the cohomological complex of the multiplications by `1, 2, 3, …` on `ℤ`
sends `x` to the family `(x, 2 x, 3 x, …)`. -/
theorem intScalars_cochainD_zero (x : ℤ) (i : ℕ) :
    cochainD intScalars intScalars_commute 0
      ((cochainZeroEquiv intScalars intScalars_commute).symm x)
      ⟨{i}, Finset.card_singleton i⟩ = ((i : ℤ) + 1) * x := by
  rw [cochainD_zero]
  rfl

/-- The second map of the cohomological complex of the multiplications by `1, 2, 3, …` on `ℤ`,
in the coordinate of `{0, 1}`: it is `x_{1} - 2 x_{0}`, the first endomorphism applied to the
coordinate of `{1}` minus the second applied to the coordinate of `{0}`. -/
theorem intScalars_cochainD_one (x : {S : Finset ℕ // S.card = 1} → ℤ) :
    cochainD intScalars intScalars_commute 1 x ⟨{0, 1}, rfl⟩ =
      x ⟨{1}, rfl⟩ - 2 * x ⟨{0}, rfl⟩ := by
  refine (cochainD_apply intScalars intScalars_commute x ⟨{0, 1}, rfl⟩).trans ?_
  have h0 : koszulSign ({0, 1} : Finset ℕ) 0 = 1 := rfl
  have h1 : koszulSign ({0, 1} : Finset ℕ) 1 = -1 := rfl
  have e0 : ({0, 1} : Finset ℕ).erase 0 = {1} := rfl
  have e1 : ({0, 1} : Finset ℕ).erase 1 = {0} := rfl
  rw [Finset.sum_pair (by decide), h0, h1, one_smul, neg_one_smul, ← sub_eq_add_neg]
  simp only [e0, e1, Finset.card_singleton, dite_true]
  show (((0 : ℕ) : ℤ) + 1) * x _ - (((1 : ℕ) : ℤ) + 1) * x _ = _
  norm_num

/-- For an infinite index set the terms are products and not direct sums: the first map of the
complex of the multiplications by `1, 2, 3, …` on `ℤ` sends `1` to a family with infinitely
many non-zero coordinates. -/
theorem intScalars_cochainD_zero_infinite :
    {T : {T : Finset ℕ // T.card = 0 + 1} | cochainD intScalars intScalars_commute 0
      ((cochainZeroEquiv intScalars intScalars_commute).symm 1) T ≠ 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun i : ℕ => (⟨{i}, Finset.card_singleton i⟩ : {T : Finset ℕ // T.card = 0 + 1}))
    (fun i j h => Finset.singleton_injective (congrArg Subtype.val h)) fun i => ?_
  show _ ≠ _
  rw [intScalars_cochainD_zero, mul_one]
  omega

/-! ### The example of the source: the de Rham complex of a polynomial ring -/

/-- The derivative `d/dX` as an endomorphism of the abelian group `ℤ[X]`. -/
def derivativeEnd : AddMonoid.End (Polynomial ℤ) :=
  (Polynomial.derivative : Polynomial ℤ →ₗ[ℤ] Polynomial ℤ).toAddMonoidHom

/-- A family with one member is pairwise commuting. -/
theorem pairwise_commute_unit (g : Unit → AddMonoid.End M) :
    Pairwise fun i j => Commute (g i) (g j) :=
  fun i j h => absurd (Subsingleton.elim i j) h

/-- The example of the source in one variable: for the derivative `d/dX` on `ℤ[X]` the
cohomological complex is the de Rham complex `ℤ[X] → ℤ[X]`, `p ↦ p'`, and its zeroth
cohomology consists of the constants. -/
theorem derivative_cochainD_zero_eq_zero_iff (p : Polynomial ℤ) :
    cochainD (fun _ : Unit => derivativeEnd) (pairwise_commute_unit _) 0
        ((cochainZeroEquiv (fun _ : Unit => derivativeEnd) (pairwise_commute_unit _)).symm p) =
          0 ↔
      ∃ c : ℤ, p = Polynomial.C c := by
  rw [cochainD_zero_eq_zero_iff]
  constructor
  · intro h
    have h' : Polynomial.derivative p = 0 := h ()
    exact ⟨p.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.derivative_eq_zero.1 h')⟩
  · rintro ⟨c, rfl⟩ _
    exact Polynomial.derivative_C

/-! ### The homological complex -/

/-- The component `M_T → M_S` of the differential of the homological complex for
`S = T ∖ {j}`: it is `ε(S, T) f_j`. -/
theorem chainD_single_apply_erase {k : ℕ} (T : {T : Finset I // T.card = k + 1}) (j : I)
    (hj : j ∈ T.1) (y : M) :
    chainD f hf k (Finsupp.single T y) (eraseIdx T j hj) = koszulSign T.1 j • f j y := by
  rw [chainD_single, Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨j, hj⟩]
  · exact Finsupp.single_eq_same
  · intro i _ hij
    refine Finsupp.single_eq_of_ne fun heq => hij (Subtype.ext ?_)
    have he : T.1.erase j = T.1.erase i := congrArg Subtype.val heq
    by_contra hne
    exact Finset.notMem_erase (i : I) T.1 (he ▸ Finset.mem_erase.2 ⟨hne, i.2⟩)
  · intro h
    exact absurd (Finset.mem_attach _ _) h

/-- The differential of the homological complex has no component `M_T → M_S` when
`S ⊄ T`. -/
theorem chainD_single_apply_of_not_subset {k : ℕ} (T : {T : Finset I // T.card = k + 1})
    (S : {S : Finset I // S.card = k}) (hST : ¬ S.1 ⊆ T.1) (y : M) :
    chainD f hf k (Finsupp.single T y) S = 0 := by
  rw [chainD_single, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne fun heq => hST ?_
  have he : S.1 = T.1.erase j := congrArg Subtype.val heq
  exact he ▸ Finset.erase_subset _ _

/-- The differential `koszulChainMap f 0` on the copy of `M` labelled by `{i}` is `f_i`, into
the copy labelled by the empty set. -/
theorem koszulChainMap_zero_single (i : I) (y : M) :
    koszulChainMap f 0 (Finsupp.single ⟨{i}, Finset.card_singleton i⟩ y) =
      Finsupp.single ⟨∅, Finset.card_empty⟩ (f i y) := by
  rw [koszulChainMap_single, Finset.sum_eq_single ⟨i, Finset.mem_singleton_self i⟩]
  · rw [koszulSign_singleton, one_smul]
    exact congrArg (fun S => Finsupp.single S (f i y)) (Subtype.ext (Finset.erase_singleton i))
  · intro j _ hj
    exact absurd (Subtype.ext (Finset.mem_singleton.1 j.2)) hj
  · intro h
    exact absurd (Finset.mem_attach _ _) h

/-- The differential of the homological complex on the copy of `M` labelled by `{i}` is
`f_i`, into the copy labelled by the empty set. -/
theorem chainD_zero_single (i : I) (y : M) :
    chainD f hf 0 (Finsupp.single ⟨{i}, Finset.card_singleton i⟩ y) =
      Finsupp.single ⟨∅, Finset.card_empty⟩ (f i y) := by
  rw [chainD_eq]
  exact koszulChainMap_zero_single f i y

/-- The map from degree `1` to degree `0` of the homological complex is
`(x_i)_{i ∈ I} ↦ ∑_i f_i x_i`. -/
theorem chainD_zero (s : Finset I) (x : I → M) :
    chainD f hf 0 (∑ i ∈ s, Finsupp.single ⟨{i}, Finset.card_singleton i⟩ (x i)) =
      Finsupp.single ⟨∅, Finset.card_empty⟩ (∑ i ∈ s, f i (x i)) := by
  rw [map_sum, Finsupp.single_finsetSum]
  exact Finset.sum_congr rfl fun i _ => chainD_zero_single f hf i (x i)

/-- The map from degree `1` to degree `0` of the homological complex of the multiplications by
`1, 2, 3, …` on `ℤ` is `(y_0, y_1, y_2, …) ↦ y_0 + 2 y_1 + 3 y_2 + ⋯`: on the copy of `ℤ`
labelled by `{i}` it is the multiplication by `i + 1`. -/
theorem intScalars_chainD_zero (i : ℕ) (y : ℤ) :
    chainD intScalars intScalars_commute 0 (Finsupp.single ⟨{i}, Finset.card_singleton i⟩ y) =
      Finsupp.single ⟨∅, Finset.card_empty⟩ (((i : ℤ) + 1) * y) :=
  chainD_zero_single intScalars intScalars_commute i y

/-- The two complexes have the same components: the component `M_T → M_S` of the homological
differential is the component `M_S → M_T` of the cohomological one. -/
theorem chainD_single_apply_eq_cochainD_single_apply {k : ℕ}
    (S : {S : Finset I // S.card = k}) (T : {T : Finset I // T.card = k + 1}) (y : M) :
    chainD f hf k (Finsupp.single T y) S = cochainD f hf k (Pi.single S y) T := by
  by_cases hST : S.1 ⊆ T.1
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show (T.1 \ S.1).card = 1 by
      rw [Finset.card_sdiff_of_subset hST, T.2, S.2, Nat.add_sub_cancel_left])
    have hjT : j ∈ T.1 := (Finset.mem_sdiff.1 (hj ▸ Finset.mem_singleton_self j)).1
    have hjS : j ∉ S.1 := (Finset.mem_sdiff.1 (hj ▸ Finset.mem_singleton_self j)).2
    have hT : T.1 = insert j S.1 := by
      rw [← Finset.sdiff_union_of_subset hST, hj, Finset.insert_eq]
    obtain rfl : T = insertIdx S j hjS := Subtype.ext hT
    have hS : eraseIdx (insertIdx S j hjS) j hjT = S :=
      Subtype.ext (Finset.erase_insert hjS)
    rw [cochainD_single_insert]
    exact (congrArg (chainD f hf k (Finsupp.single (insertIdx S j hjS) y)) hS.symm).trans
      (chainD_single_apply_erase f hf (insertIdx S j hjS) j hjT y)
  · rw [chainD_single_apply_of_not_subset f hf T S hST,
      cochainD_single_of_not_subset f hf S T hST]

/-! ### A finite index set -/

/-- For a finite index set products and direct sums agree: every family over the `k`-element
subsets is finitely supported, so the terms of the two complexes are the same groups. -/
theorem bijective_coe_of_fintype [Fintype I] (k : ℕ) :
    Function.Bijective
      (fun (z : (koszulComplexes f hf).2.X k) (S : {S : Finset I // S.card = k}) =>
        (show {S : Finset I // S.card = k} →₀ M from z) S :
        (koszulComplexes f hf).2.X k → (koszulComplexes f hf).1.X k) :=
  (Finsupp.equivFunOnFinite (α := {S : Finset I // S.card = k}) (M := M)).bijective

/-- Above the number of elements of a finite index set the terms of the two complexes are
zero: there is no subset with more elements than the index set. -/
theorem subsingleton_X_of_lt [Fintype I] {k : ℕ} (h : Fintype.card I < k) :
    Subsingleton ((koszulComplexes f hf).1.X k) ∧
      Subsingleton ((koszulComplexes f hf).2.X k) := by
  have hE : IsEmpty {S : Finset I // S.card = k} := ⟨fun S => by
    have := Finset.card_le_univ S.1
    omega⟩
  exact ⟨(inferInstance : Subsingleton ({S : Finset I // S.card = k} → M)),
    (inferInstance : Subsingleton ({S : Finset I // S.card = k} →₀ M))⟩

/-! ### A finite index set: the two complexes agree up to a shift -/

section shift

variable [Fintype I]

/-- The sign `(-1)^(r_1 + ⋯ + r_k)` of a subset `{s_1, …, s_k}` of a finite index set, where
`r_i` is the number of elements of the index set below `s_i`. -/
def shiftSign (S : Finset I) : ℤ :=
  (-1) ^ ∑ s ∈ S, (Finset.univ.filter (· < s)).card

theorem shiftSign_mul_self (S : Finset I) : shiftSign S * shiftSign S = 1 := by
  rw [shiftSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem shiftSign_insert (S : Finset I) {j : I} (hj : j ∉ S) :
    shiftSign (insert j S) = (-1) ^ (Finset.univ.filter (· < j)).card * shiftSign S := by
  rw [shiftSign, Finset.sum_insert hj, pow_add, shiftSign]

/-- The complement of a `k`-element subset of an index set with `k + k'` elements. -/
def complIdx {k k' : ℕ} (h : k + k' = Fintype.card I) (S : {S : Finset I // S.card = k}) :
    {T : Finset I // T.card = k'} :=
  ⟨S.1ᶜ, by rw [Finset.card_compl, S.2]; omega⟩

theorem complIdx_complIdx {k k' : ℕ} (h : k + k' = Fintype.card I)
    (h' : k' + k = Fintype.card I) (S : {S : Finset I // S.card = k}) :
    complIdx h' (complIdx h S) = S :=
  Subtype.ext (compl_compl S.1)

/-- The shift between the terms of the two complexes over an index set with `k + k'` elements:
a family `x` over the `k`-element subsets goes to the family over the `k'`-element subsets
whose coordinate at `T` is `x` at the complement of `T`, with the sign `shiftSign`. -/
def shiftEquiv (k k' : ℕ) (h : k + k' = Fintype.card I) :
    ({S : Finset I // S.card = k} → M) ≃+ ({T : Finset I // T.card = k'} →₀ M) where
  toFun x := Finsupp.equivFunOnFinite.symm fun T =>
    shiftSign (T.1ᶜ) • x (complIdx (k := k') (k' := k) (by omega) T)
  invFun z S := shiftSign S.1 • z (complIdx h S)
  left_inv x := by
    funext S
    show shiftSign S.1 • (shiftSign ((complIdx h S).1ᶜ) •
      x (complIdx (k := k') (k' := k) (by omega) (complIdx h S))) = x S
    rw [complIdx_complIdx, show (complIdx h S).1ᶜ = S.1 from compl_compl S.1, smul_smul,
      shiftSign_mul_self, one_smul]
  right_inv z := by
    ext T
    show shiftSign T.1ᶜ • (shiftSign (complIdx (k := k') (k' := k) (by omega) T).1 •
      z (complIdx h (complIdx (k := k') (k' := k) (by omega) T))) = z T
    rw [complIdx_complIdx, show (complIdx (k := k') (k' := k) (by omega) T).1 = T.1ᶜ from rfl,
      smul_smul, shiftSign_mul_self, one_smul]
  map_add' x y := by
    ext T
    show shiftSign T.1ᶜ • (x + y) _ = shiftSign T.1ᶜ • x _ + shiftSign T.1ᶜ • y _
    rw [Pi.add_apply, smul_add]

theorem shiftEquiv_apply (k k' : ℕ) (h : k + k' = Fintype.card I)
    (x : {S : Finset I // S.card = k} → M) (T : {T : Finset I // T.card = k'}) :
    shiftEquiv k k' h x T =
      shiftSign (T.1ᶜ) • x (complIdx (k := k') (k' := k) (by omega) T) :=
  rfl

/-- The shift carries the copy of `M` labelled by `S` to the copy labelled by the complement
of `S`, by the sign of `S`. -/
theorem shiftEquiv_single (k k' : ℕ) (h : k + k' = Fintype.card I)
    (S : {S : Finset I // S.card = k}) (y : M) :
    shiftEquiv k k' h (Pi.single S y) = Finsupp.single (complIdx h S) (shiftSign S.1 • y) := by
  ext T
  rw [shiftEquiv_apply]
  by_cases hT : T = complIdx h S
  · subst hT
    rw [complIdx_complIdx, Pi.single_eq_same, Finsupp.single_eq_same,
      show (complIdx h S).1ᶜ = S.1 from compl_compl S.1]
  · have hne : complIdx (k := k') (k' := k) (by omega) T ≠ S := fun heq =>
      hT (by rw [← heq, complIdx_complIdx])
    rw [Pi.single_eq_of_ne hne, smul_zero, Finsupp.single_eq_of_ne hT]

/-- For a finite index set with `d` elements the homological and the cohomological complex are
isomorphic up to a shift: the shifts carry the differential of the cohomological complex from
degree `k` to degree `k + 1` to the differential of the homological complex from degree
`d - k` to degree `d - k - 1`. -/
theorem shiftEquiv_cochainD (k k' : ℕ) (h : k + k' + 1 = Fintype.card I)
    (x : (koszulComplexes f hf).1.X k) :
    shiftEquiv (k + 1) k' (by omega) (cochainD f hf k x) =
      chainD f hf k' (shiftEquiv k (k' + 1) (by omega) x) := by
  suffices H : ((shiftEquiv (M := M) (k + 1) k' (by omega)).toAddMonoidHom.comp
      (cochainD f hf k)) =
      (chainD f hf k').comp (shiftEquiv (M := M) k (k' + 1) (by omega)).toAddMonoidHom from
    DFunLike.congr_fun H x
  refine AddMonoidHom.functions_ext _ _ _ fun S y => ?_
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [shiftEquiv_single]
  ext T
  rw [chainD_single_apply_eq_cochainD_single_apply, shiftEquiv_apply]
  by_cases hd : Disjoint S.1 T.1
  · obtain ⟨j, hj⟩ : ∃ j, (S.1 ∪ T.1)ᶜ = {j} := Finset.card_eq_one.1 (by
      rw [Finset.card_compl, Finset.card_union_of_disjoint hd, S.2, T.2]
      omega)
    have hjU : j ∉ S.1 ∪ T.1 := Finset.mem_compl.1 (hj ▸ Finset.mem_singleton_self j)
    have hjS : j ∉ S.1 := fun hh => hjU (Finset.mem_union_left _ hh)
    have hjT : j ∉ T.1 := fun hh => hjU (Finset.mem_union_right _ hh)
    have hmem : ∀ i, i ∈ S.1 ∨ i ∈ T.1 ∨ i = j := fun i => by
      by_cases hi : i ∈ S.1 ∪ T.1
      · rcases Finset.mem_union.1 hi with hi | hi
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Finset.mem_singleton.1 (hj ▸ Finset.mem_compl.2 hi)))
    have hTc : T.1ᶜ = insert j S.1 := by
      ext i
      rw [Finset.mem_compl, Finset.mem_insert]
      constructor
      · intro hi
        rcases hmem i with h1 | h1 | h1
        · exact Or.inr h1
        · exact absurd h1 hi
        · exact Or.inl h1
      · rintro (rfl | hi)
        · exact hjT
        · exact fun hiT => Finset.disjoint_left.1 hd hi hiT
    have hSc : S.1ᶜ = insert j T.1 := by
      ext i
      rw [Finset.mem_compl, Finset.mem_insert]
      constructor
      · intro hi
        rcases hmem i with h1 | h1 | h1
        · exact absurd h1 hi
        · exact Or.inr h1
        · exact Or.inl h1
      · rintro (rfl | hi)
        · exact hjS
        · exact fun hiS => Finset.disjoint_left.1 hd hiS hi
    have h1 : complIdx (k := k') (k' := k + 1) (by omega) T = insertIdx S j hjS :=
      Subtype.ext hTc
    have h2 : complIdx (k := k) (k' := k' + 1) (by omega) S = insertIdx T j hjT :=
      Subtype.ext hSc
    rw [h1, h2, cochainD_single_insert, cochainD_single_insert, map_zsmul, smul_smul, smul_smul,
      hTc, shiftSign_insert _ hjS, koszulSign_insert, koszulSign_insert]
    congr 1
    have hrank : (Finset.univ.filter (· < j)).card =
        (S.1.filter (· < j)).card + (T.1.filter (· < j)).card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hd)]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hi
        rcases hmem i with h1 | h1 | h1
        · exact Or.inl ⟨h1, hi⟩
        · exact Or.inr ⟨h1, hi⟩
        · exact absurd (h1 ▸ hi) (lt_irrefl j)
      · rintro (hi | hi) <;> exact hi.2
    have ha : ((-1 : ℤ) ^ (S.1.filter (· < j)).card) * ((-1) ^ (S.1.filter (· < j)).card) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hrank, pow_add]
    calc (-1 : ℤ) ^ (S.1.filter (· < j)).card * (-1) ^ (T.1.filter (· < j)).card * shiftSign S.1 *
          (-1) ^ (S.1.filter (· < j)).card
        = ((-1 : ℤ) ^ (S.1.filter (· < j)).card * (-1) ^ (S.1.filter (· < j)).card) *
          ((-1) ^ (T.1.filter (· < j)).card * shiftSign S.1) := by ring
      _ = (-1) ^ (T.1.filter (· < j)).card * shiftSign S.1 := by rw [ha, one_mul]
  · have h1 : ¬ S.1 ⊆ (complIdx (k := k') (k' := k + 1) (by omega) T).1 := fun hsub =>
      hd (Finset.disjoint_left.2 fun i hiS hiT => Finset.mem_compl.1 (hsub hiS) hiT)
    have h2 : ¬ T.1 ⊆ (complIdx (k := k) (k' := k' + 1) (by omega) S).1 := fun hsub =>
      hd (Finset.disjoint_left.2 fun i hiS hiT => Finset.mem_compl.1 (hsub hiT) hiS)
    rw [cochainD_single_of_not_subset f hf S _ h1, cochainD_single_of_not_subset f hf T _ h2,
      smul_zero]

end shift

/-! ### Finitely many endomorphisms: the complex on exterior powers -/

section exterior

open Module.End.KoszulSanity exteriorPower
open scoped TensorProduct

/-- For `I = {0 < ⋯ < d - 1}` the cohomological differential is the Koszul differential
`Module.End.koszulDifferential` on `⋀^p ℤᵈ ⊗ A`: in the coordinates of the basis of ordered
wedges the two are the same. -/
theorem stdCoord_koszulDifferential_eq_cochainD {A : Type} [AddCommGroup A] {d : ℕ}
    (g : Fin d → AddMonoid.End A) (hg : ∀ i j, Commute (g i) (g j)) (p : ℕ)
    (x : ⋀[ℤ]^p (Fin d → ℤ) ⊗[ℤ] A)
    (T : {T : Finset (Fin d) // T.card = p + 1}) :
    stdCoord ℤ A d (p + 1)
        (Module.End.koszulDifferential (fun i => (g i).toIntLinearMap) p x)
        (Set.powersetCard.ofCard T.2) =
      cochainD g (fun i j _ => hg i j) p (fun S =>
        stdCoord ℤ A d p x
          (Set.powersetCard.ofCard S.2)) T := by
  obtain ⟨z, rfl⟩ := (stdCoord ℤ A d p).symm.surjective x
  induction z using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact (congrFun (map_zero (cochainD g (fun i j _ => hg i j) p)) T).symm
  | add z₁ z₂ h₁ h₂ =>
    have e : (fun S : {S : Finset (Fin d) // S.card = p} =>
        stdCoord ℤ A d p
          ((stdCoord ℤ A d p).symm
            (z₁ + z₂)) (Set.powersetCard.ofCard S.2)) =
        (fun S => stdCoord ℤ A d p
          ((stdCoord ℤ A d p).symm z₁)
            (Set.powersetCard.ofCard S.2)) +
        fun S => stdCoord ℤ A d p
          ((stdCoord ℤ A d p).symm z₂)
            (Set.powersetCard.ofCard S.2) := by
      funext S
      simp only [map_add, Finsupp.add_apply, Pi.add_apply]
    rw [e]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) h₁ h₂).trans
      (congrFun (map_add (cochainD g (fun i j _ => hg i j) p) _ _) T).symm)
    simp only [map_add, Finsupp.add_apply]
  | single S a =>
    have hx : (stdCoord ℤ A d p).symm
        (Finsupp.single S a) = stdBasis ℤ d p S ⊗ₜ a := stdCoord_symm_single S a
    have hF : (fun S' : {S : Finset (Fin d) // S.card = p} =>
        stdCoord ℤ A d p
          (stdBasis ℤ d p S ⊗ₜ a) (Set.powersetCard.ofCard S'.2)) =
        Pi.single (⟨S.val, S.prop⟩ : {S : Finset (Fin d) // S.card = p}) a := by
      funext S'
      rw [stdCoord_stdBasis_tmul, Finsupp.single_apply, Pi.single_apply]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · exact Subtype.ext (congrArg Subtype.val h).symm
      · exact Subtype.ext (congrArg Subtype.val h).symm
    rw [hx, hF]
    by_cases hST : S.val ⊆ T.1
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show (T.1 \ S.val).card = 1 by
        rw [Finset.card_sdiff_of_subset hST, T.2, S.prop, Nat.add_sub_cancel_left])
      have hjS : j ∉ S.val := (Finset.mem_sdiff.1 (hj ▸ Finset.mem_singleton_self j)).2
      have hT : T.1 = insert j S.val := by
        rw [← Finset.sdiff_union_of_subset hST, hj, Finset.insert_eq]
      obtain rfl : T = KoszulOrderedSanity.insertIdx ⟨S.val, S.prop⟩ j hjS := Subtype.ext hT
      have h1 := koszulDifferential_coord_insert (fun i => (g i).toIntLinearMap) S a j hjS
      have h2 := cochainD_single_insert g (fun i j _ => hg i j)
        (⟨S.val, S.prop⟩ : {S : Finset (Fin d) // S.card = p}) j hjS a
      rw [h2, koszulSign_insert]
      exact h1
    · exact (koszulDifferential_coord_of_not_subset (fun i => (g i).toIntLinearMap) S a
        (Set.powersetCard.ofCard T.2) hST).trans
        (cochainD_single_of_not_subset g (fun i j _ => hg i j)
          (⟨S.val, S.prop⟩ : {S : Finset (Fin d) // S.card = p}) T hST a).symm

end exterior

end AddMonoid.End.KoszulOrderedSanity

end
