import Canon.Published3.PottsModel.TransferMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Tests for the transfer matrices of the Potts model on connectivity states

The join and detach operators satisfy the relations of the Temperley–Lieb algebra. For a number `c`
of colours the transfer matrix gives the sum over all colourings that defines the partition function
of the Potts model. Two small graphs have the expected values, with a general weight of the cycles.
-/

namespace Published3.PottsModel.TransferMatrix.Sanity

open Finsupp hiding update

open Function (update)

variable {ι R : Type*} [CommSemiring R]

/-- The points that are equivalent once the classes of `i` and `j` are joined. -/
private theorem sup_apply (r : Setoid ι) (i j x y : ι) :
    (r ⊔ Relation.EqvGen.setoid fun x y => x = i ∧ y = j) x y ↔
      r x y ∨ (r x i ∧ r j y) ∨ (r x j ∧ r i y) := by
  constructor
  · let s : Setoid ι :=
      { r := fun x y => r x y ∨ (r x i ∧ r j y) ∨ (r x j ∧ r i y)
        iseqv := by
          refine ⟨fun x => .inl (r.refl x), fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
          · rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
            · exact .inl (r.symm h)
            · exact .inr (.inr ⟨r.symm h', r.symm h⟩)
            · exact .inr (.inl ⟨r.symm h', r.symm h⟩)
          · rcases h with h | ⟨h, h1⟩ | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h2⟩ | ⟨h', h2⟩
            · exact .inl (r.trans h h')
            · exact .inr (.inl ⟨r.trans h h', h2⟩)
            · exact .inr (.inr ⟨r.trans h h', h2⟩)
            · exact .inr (.inl ⟨h, r.trans h1 h'⟩)
            · exact .inr (.inl ⟨h, h2⟩)
            · exact .inl (r.trans h h2)
            · exact .inr (.inr ⟨h, r.trans h1 h'⟩)
            · exact .inl (r.trans h h2)
            · exact .inr (.inr ⟨h, h2⟩) }
    have h : r ⊔ Relation.EqvGen.setoid (fun x y => x = i ∧ y = j) ≤ s :=
      sup_le (fun _ _ h => .inl h) (Setoid.eqvGen_le fun x y ⟨hx, hy⟩ =>
        .inr (.inl ⟨hx ▸ r.refl _, hy ▸ r.refl _⟩))
    exact fun hxy => h hxy
  · have h1 : r ≤ r ⊔ Relation.EqvGen.setoid fun x y => x = i ∧ y = j := le_sup_left
    have h2 : (r ⊔ Relation.EqvGen.setoid fun x y => x = i ∧ y = j) i j :=
      (le_sup_right : _ ≤ r ⊔ Relation.EqvGen.setoid fun x y => x = i ∧ y = j)
        (.rel _ _ ⟨rfl, rfl⟩)
    rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact h1 h
    · exact Setoid.trans' _ (h1 h) (Setoid.trans' _ h2 (h1 h'))
    · exact Setoid.trans' _ (h1 h) (Setoid.trans' _ (Setoid.symm' _ h2) (h1 h'))

/-- The join operator on a partition. -/
private theorem join_single (d : R) (i j : ι) (r : Setoid ι) :
    (r i j → joinOperator d i j (single r 1) = d • single r 1) ∧
      (¬ r i j → joinOperator d i j (single r 1) =
        single (r ⊔ Relation.EqvGen.setoid fun x y => x = i ∧ y = j) 1) := by
  constructor <;> intro h <;> simp [joinOperator, h]

/-- The detach operator on a partition. -/
private theorem detach_single (c : R) (i : ι) (r : Setoid ι) :
    ((∀ x, r i x → x = i) → detachOperator c i (single r 1) = c • single r 1) ∧
      (¬ (∀ x, r i x → x = i) → detachOperator c i (single r 1) =
        single (r ⊓ Setoid.ker (· = i)) 1) := by
  constructor <;> intro h
  · simp only [detachOperator, linearCombination_single, one_smul, if_pos h, smul_single', mul_one]
  · simp only [detachOperator, linearCombination_single, one_smul, if_neg h]

/-- Once the site `i` is detached it is a block of its own. -/
private theorem eq_of_detached (r : Setoid ι) (i x : ι) (h : (r ⊓ Setoid.ker (· = i)) i x) :
    x = i :=
  h.2.mp rfl

/-- A site that is detached and joined to its block again. -/
private theorem join_detach (c d : R) {i j : ι} (hij : i ≠ j) {r : Setoid ι} (h : r i j) :
    joinOperator d i j (detachOperator c i (single r 1)) = single r 1 := by
  rw [(detach_single c i r).2 fun h' => hij (h' j h).symm,
    (join_single d i j _).2 fun h' => hij (eq_of_detached r i j h').symm]
  congr 1
  ext x y
  refine (sup_apply _ i j x y).trans ⟨?_, fun hxy => ?_⟩
  · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h1.1
    · exact r.trans h1.1 (r.trans h h2.1)
    · exact r.trans h1.1 (r.trans (r.symm h) h2.1)
  · by_cases hx : x = i <;> by_cases hy : y = i
    · exact .inl ⟨hxy, by simp [hx, hy]⟩
    · subst hx
      exact .inr (.inl ⟨⟨r.refl _, rfl⟩, r.trans (r.symm h) hxy,
        by simp [Setoid.ker_def, hy, hij.symm]⟩)
    · subst hy
      exact .inr (.inr ⟨⟨r.trans hxy h, by simp [Setoid.ker_def, hx, hij.symm]⟩, r.refl _, rfl⟩)
    · exact .inl ⟨hxy, by simp [Setoid.ker_def, hx, hy]⟩

/-- A block `{i}` that is joined to another block and detached again. -/
private theorem detach_join (c d : R) {i j : ι} (hij : i ≠ j) {r : Setoid ι}
    (h : ∀ x, r i x → x = i) :
    detachOperator c i (joinOperator d i j (single r 1)) = single r 1 := by
  rw [(join_single d i j r).2 fun h' => hij (h j h').symm,
    (detach_single c i _).2 fun h' => hij (h' j ((sup_apply ..).2
      (.inr (.inl ⟨r.refl _, r.refl _⟩)))).symm]
  congr 1
  ext x y
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Setoid.ker_def, eq_iff_iff] at h2
    rcases (sup_apply _ i j x y).1 h1 with h1 | ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact h1
    · rw [h x (r.symm h1), h2.1 (h x (r.symm h1))]
    · rw [h2.2 (h y h3), h y h3]
  · refine fun hxy => ⟨(sup_apply ..).2 (.inl hxy), ?_⟩
    simp only [Setoid.ker_def, eq_iff_iff]
    exact ⟨fun hx => h y (hx ▸ hxy), fun hy => h x (hy ▸ r.symm hxy)⟩

/-- Property. The join and detach operators satisfy the relations of the Temperley–Lieb algebra. -/
theorem temperleyLieb {c d : R} {i j : ι} (hij : i ≠ j) :
    joinOperator d i j * joinOperator d i j = d • joinOperator d i j ∧
    detachOperator c i * detachOperator c i = c • detachOperator c i ∧
    joinOperator d i j * detachOperator c i * joinOperator d i j = joinOperator d i j ∧
    detachOperator c i * joinOperator d i j * detachOperator c i = detachOperator c i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine lhom_ext' fun r => LinearMap.ext_ring ?_ <;>
    simp only [LinearMap.comp_apply, lsingle_apply, Module.End.mul_apply, LinearMap.smul_apply]
  · by_cases h : r i j
    · simp only [(join_single d i j r).1 h, map_smul]
    · rw [(join_single d i j r).2 h, (join_single d i j _).1 ((sup_apply ..).2 _)]
      exact .inr (.inl ⟨r.refl _, r.refl _⟩)
  · by_cases h : ∀ x, r i x → x = i
    · simp only [(detach_single c i r).1 h, map_smul]
    · rw [(detach_single c i r).2 h, (detach_single c i _).1 (eq_of_detached r i)]
  · by_cases h : r i j
    · simp only [(join_single d i j r).1 h, map_smul, join_detach c d hij h]
    · rw [(join_single d i j r).2 h, join_detach c d hij ((sup_apply ..).2 _)]
      exact .inr (.inl ⟨r.refl _, r.refl _⟩)
  · by_cases h : ∀ x, r i x → x = i
    · simp only [(detach_single c i r).1 h, map_smul, detach_join c d hij h]
    · rw [(detach_single c i r).2 h, detach_join c d hij (eq_of_detached r i)]

/-- Degenerate case. An edge that is never present changes nothing, and a vertical edge that is
never present is a new vertex. -/
theorem operator_of_absent (c d : R) (i j : ι) :
    Step.operator c d (.edge i j 1 0) = 1 ∧
      Step.operator c d (.verticalEdge i 1 0) = Step.operator c d (.vertex i) := by
  simp [Step.operator]

/-- Property. In the Potts model two parallel edges with the couplings `v` and `w` act like one edge
with the coupling `v + w + v w`. -/
theorem operator_parallel (c v w : R) {i j : ι} (hij : i ≠ j) :
    Step.operator c 1 (.edge i j 1 v) * Step.operator c 1 (.edge i j 1 w) =
      Step.operator c 1 (.edge i j 1 (v + w + v * w)) := by
  have h := (temperleyLieb (c := c) (d := (1 : R)) hij).1
  rw [one_smul] at h
  simp only [Step.operator, one_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, h,
    add_smul, add_assoc]

/-- Property. The steps act one after the other: for two sequences of steps the transfer matrix is
the product, and the first sequence acts first. -/
theorem transferMatrix_append (c d : R) (l l' : List (Step ι R)) :
    transferMatrix c d (l ++ l') = transferMatrix c d l' * transferMatrix c d l := by
  simp [transferMatrix]

variable [Fintype ι] {C : Type*} [Fintype C]

open scoped Classical in
/-- The sum over the colours of the vertices that the steps `l` add, for the colours `σ` of the
vertices on the row at the start, of the product of the factors of the edges: `a + p` for an edge
with two ends of the same colour and `a` otherwise. -/
noncomputable def colourSum : List (Step ι R) → (ι → C) → R
  | [], _ => 1
  | .edge i j a p :: l, σ => (a + if σ i = σ j then p else 0) * colourSum l σ
  | .vertex i :: l, σ => ∑ s, colourSum l (update σ i s)
  | .verticalEdge i a p :: l, σ =>
    ∑ s, (a + if σ i = s then p else 0) * colourSum l (update σ i s)

open scoped Classical in
/-- One colour of a colouring is replaced by another one. -/
private theorem sum_update (F : (ι → C) → (ι → C) → R) (i : ι) :
    ∑ σ, ∑ s, F σ (update σ i s) = ∑ τ, ∑ s, F (update τ i s) τ := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (ι → C) × C ≃ (ι → C) × C :=
    { toFun x := (update x.1 i x.2, x.1 i)
      invFun x := (update x.1 i x.2, x.1 i)
      left_inv x := by simp
      right_inv x := by simp }
  exact Fintype.sum_equiv e _ _ fun x => by simp [e]

/-- The colouring `σ` is constant on the blocks of the partition `r`. -/
private def IsConstantOn (r : Setoid ι) (σ : ι → C) : Prop := ∀ x y, r x y → σ x = σ y

open scoped Classical in
/-- The colourings that are constant on the blocks of a partition. -/
private theorem card_colourings (r : Setoid ι) :
    (∑ σ : ι → C, if IsConstantOn r σ then (1 : R) else 0) =
      (Fintype.card C : R) ^ Fintype.card (Quotient r) := by
  rw [Finset.sum_boole, ← Nat.cast_pow, ← Fintype.card_fun, ← Fintype.card_subtype]
  exact congrArg _ (Fintype.card_congr
    { toFun := fun σ => Quotient.lift σ.1 σ.2
      invFun := fun f => ⟨fun x => f ⟦x⟧, fun _ _ h => congrArg f (Quotient.sound h)⟩
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun x => Quotient.inductionOn x fun _ => rfl })

open scoped Classical in
/-- The join operator in terms of colourings. -/
private theorem map_join {Φ : (Setoid ι →₀ R) →ₗ[R] R} {W : (ι → C) → R}
    (hΦ : ∀ r, Φ (single r 1) = ∑ σ, if IsConstantOn r σ then W σ else 0) (i j : ι) (r : Setoid ι) :
    Φ (joinOperator 1 i j (single r 1)) =
      ∑ σ, if IsConstantOn r σ then if σ i = σ j then W σ else 0 else 0 := by
  by_cases h : r i j
  · rw [(join_single 1 i j r).1 h, one_smul, hΦ]
    refine Finset.sum_congr rfl fun σ _ => if_ctx_congr Iff.rfl (fun hσ => ?_) fun _ => rfl
    rw [if_pos (hσ i j h)]
  · rw [(join_single 1 i j r).2 h, hΦ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← ite_and]
    refine if_congr ⟨fun hσ => ⟨fun x y hxy => hσ x y ((sup_apply ..).2 (.inl hxy)),
      hσ i j ((sup_apply ..).2 (.inr (.inl ⟨r.refl _, r.refl _⟩)))⟩,
      fun ⟨hσ, hij⟩ x y hxy => ?_⟩ rfl rfl
    rcases (sup_apply ..).1 hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hσ x y h1
    · rw [hσ x i h1, hij, hσ j y h2]
    · rw [hσ x j h1, ← hij, hσ i y h2]

open scoped Classical in
/-- The detach operator in terms of colourings. -/
private theorem map_detach {Φ : (Setoid ι →₀ R) →ₗ[R] R} {W : (ι → C) → R}
    (hΦ : ∀ r, Φ (single r 1) = ∑ σ, if IsConstantOn r σ then W σ else 0) (i : ι) (r : Setoid ι) :
    Φ (detachOperator (Fintype.card C : R) i (single r 1)) =
      ∑ σ, if IsConstantOn r σ then ∑ s, W (update σ i s) else 0 := by
  have h1 := sum_update (fun σ τ => if IsConstantOn r σ then W τ else 0) i
  have h2 (σ : ι → C) : ∑ s, (if IsConstantOn r σ then W (update σ i s) else 0) =
      if IsConstantOn r σ then ∑ s, W (update σ i s) else 0 := by
    split_ifs <;> simp
  rw [← Finset.sum_congr rfl fun σ _ => h2 σ, h1]
  by_cases h : ∀ x, r i x → x = i
  · rw [(detach_single _ i r).1 h, map_smul, hΦ, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h3 s : IsConstantOn r (update τ i s) ↔ IsConstantOn r τ := by
      refine forall₃_congr fun x y hxy => ?_
      obtain rfl | hx := eq_or_ne x i
      · rw [h y hxy]; exact iff_of_true rfl rfl
      · have hy : y ≠ i := by rintro rfl; exact hx (h x (r.symm hxy))
        rw [Function.update_of_ne hx, Function.update_of_ne hy]
    simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [(detach_single _ i r).2 h, hΦ]
    simp only [not_forall] at h
    obtain ⟨j, hij, hj⟩ := h
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h3 s : IsConstantOn r (update τ i s) ↔
        s = τ j ∧ IsConstantOn (r ⊓ Setoid.ker (· = i)) τ := by
      constructor
      · refine fun h => ⟨by simpa [hj] using h i j hij, fun x y hxy => ?_⟩
        have h4 : x = i ↔ y = i := iff_of_eq hxy.2
        by_cases hx : x = i
        · rw [hx, h4.1 hx]
        · simpa [hx, mt h4.2 hx] using h x y hxy.1
      · rintro ⟨rfl, h⟩ x y hxy
        by_cases hx : x = i <;> by_cases hy : y = i
        · rw [hx, hy]
        · subst hx
          simpa [hy] using h j y ⟨r.trans (r.symm hij) hxy, by simp [Setoid.ker_def, hj, hy]⟩
        · subst hy
          simpa [hx] using h x j ⟨r.trans hxy hij, by simp [Setoid.ker_def, hj, hx]⟩
        · simpa [hx, hy] using h x y ⟨hxy, by simp [Setoid.ker_def, hx, hy]⟩
    simp only [h3, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]

open scoped Classical in
/-- The value of the partition function for a row whose sites are connected as in `r`. -/
private theorem value_eq_sum (l : List (Step ι R)) (r : Setoid ι) :
    linearCombination R (fun r : Setoid ι => (Fintype.card C : R) ^ Fintype.card (Quotient r))
      (transferMatrix (Fintype.card C : R) 1 l (single r 1)) =
      ∑ σ : ι → C, if IsConstantOn r σ then colourSum l σ else 0 := by
  induction l generalizing r with
  | nil => simp only [transferMatrix, List.map_nil, List.reverse_nil, List.prod_nil,
      Module.End.one_apply, linearCombination_single, one_smul, colourSum, card_colourings]
  | cons s l ih =>
    have h v : transferMatrix (Fintype.card C : R) 1 (s :: l) v =
        transferMatrix (Fintype.card C : R) 1 l (s.operator (Fintype.card C : R) 1 v) := by
      simp [transferMatrix]
    rw [h]
    let Φ := linearCombination R (fun r : Setoid ι => (Fintype.card C : R) ^
      Fintype.card (Quotient r)) ∘ₗ transferMatrix (Fintype.card C : R) 1 l
    change Φ _ = _
    match s with
    | .edge i j a p =>
      simp only [Step.operator, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_add, map_smul, map_join (Φ := Φ) ih]
      rw [show Φ (single r 1) = _ from ih r, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [colourSum]
      split_ifs <;> ring
    | .vertex i => exact map_detach (Φ := Φ) ih i r
    | .verticalEdge i a p =>
      simp only [Step.operator, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_add, map_smul, map_detach (Φ := Φ) ih]
      rw [show Φ (single r 1) = _ from ih r, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [colourSum]
      split_ifs
      · simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, ite_mul]
      · ring

open scoped Classical in
/-- Property. With `c` colours and `d = 1` the transfer matrix gives the partition function of the
Potts model: the sum over all colourings of the vertices of the product of the factors of the
edges. -/
theorem partitionFunction_eq_sum (l : List (Step ι R)) :
    partitionFunction (Fintype.card C : R) 1 l = ∑ σ : ι → C, colourSum l σ := by
  refine (value_eq_sum l ⊥).trans (Finset.sum_congr rfl fun σ _ => if_pos ?_)
  rintro x y rfl
  rfl

/-- Example. On one site every edge goes to a new vertex: the graph is a path with `n` edges, and
each edge contributes the factor `a c + p`. -/
theorem path (c d a p : R) (n : ℕ) :
    partitionFunction c d (List.replicate n (.verticalEdge () a p)) = c * (a * c + p) ^ n := by
  have h : transferMatrix c d (List.replicate n (.verticalEdge () a p)) (single ⊥ 1) =
      (a * c + p) ^ n • single ⊥ 1 := by
    induction n with
    | zero => simp [transferMatrix]
    | succ n ih =>
      have h1 : transferMatrix c d (List.replicate (n + 1) (.verticalEdge () a p)) (single ⊥ 1) =
          transferMatrix c d (List.replicate n (.verticalEdge () a p))
            (Step.operator c d (.verticalEdge () a p) (single ⊥ 1)) := by
        simp [transferMatrix, List.replicate_succ]
      rw [h1, Step.operator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        (detach_single c () ⊥).1 fun _ _ => rfl, Module.End.one_apply, smul_smul, ← add_smul,
        map_smul, ih, smul_smul, pow_succ']
  simp [partitionFunction, h, mul_comm]

/-- Example. Two vertices with two parallel edges: the set of both edges has a cycle and the weight
`d`. -/
theorem double_edge (c d a p b q : R) :
    partitionFunction c d [.edge (0 : Fin 2) 1 a p, .edge 0 1 b q] =
      a * b * c ^ 2 + (a * q + p * b) * c + p * q * c * d := by
  have h := (join_single d (0 : Fin 2) 1 ⊥).2 fun h => absurd h (by decide : (0 : Fin 2) ≠ 1)
  have h1 := (sup_apply ⊥ (0 : Fin 2) 1 0 1).2 (.inr (.inl ⟨rfl, rfl⟩))
  generalize (⊥ : Setoid (Fin 2)) ⊔ Relation.EqvGen.setoid (fun x y => x = 0 ∧ y = 1) = r at h h1
  have h2 [Fintype (Quotient r)] : Fintype.card (Quotient r) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟦0⟧, fun x => Quotient.inductionOn x fun x => Quotient.sound (by
      obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · exact r.refl _
      · exact r.symm h1)⟩
  have h3 [Fintype (Quotient (⊥ : Setoid (Fin 2)))] :
      Fintype.card (Quotient (⊥ : Setoid (Fin 2))) = 2 :=
    (Fintype.card_of_bijective (f := Quotient.mk (⊥ : Setoid (Fin 2)))
      ⟨fun _ _ h => Quotient.exact h, Quotient.exists_rep⟩).symm
  simp only [partitionFunction, transferMatrix, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one,
    Module.End.mul_apply, Step.operator, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_add, map_smul, h, (join_single d (0 : Fin 2) 1 r).1 h1,
    linearCombination_single, smul_eq_mul, h2, h3, pow_one]
  ring

end Published3.PottsModel.TransferMatrix.Sanity
