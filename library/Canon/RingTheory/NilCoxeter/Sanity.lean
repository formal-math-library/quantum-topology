/-
Tests for the nilCoxeter ring and for the elements attached to permutations.
-/
import Canon.RingTheory.NilCoxeter
import Canon.Lemmas.Garside.PermBraid
import Canon.Lemmas.NilCoxeter.PermModule
import Canon.Lemmas.Soergel.DemazureRelations
import Canon.RingTheory.NilHecke.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests for `NilCoxeterRing` and `NilCoxeterRing.ofPerm`

* The ring: it is the universal ring with elements satisfying the three families of relations
  (`existsUnique_ringHom`); no generator is a unit (`not_isUnit_gen`), none is zero
  (`gen_ne_zero`), different generators are different (`gen_injective`), and neighbouring
  generators do not commute (`gen_mul_gen_ne`). The divided difference operators on polynomials
  realise it (`exists_ringHom_demazure`), as do the ascent operators on the free abelian group on
  the permutations (`permRep_gen`). It is the ring `NilCoxeterAlgebra ℤ m`
  (`exists_ringEquiv_nilCoxeterAlgebra`).
* Reduced words: a word of `w` is reduced exactly when its length is the number of inversions of
  `w` (`isReducedWord_iff`); every permutation has one (`exists_isReducedWord`); `s₀ s₀` is not a
  reduced word of the identity (`not_isReducedWord_zero_zero`).
* The elements `u_w`: `u_w` is the product of the generators along every reduced word of `w`
  (`ofPerm_eq_prod`), while the product along a word that is not reduced is zero
  (`prod_map_gen_eq_zero`); `u_1 = 1` and `u_{s_i} = u_i`; `u_v u_w = u_{vw}` when the numbers of
  inversions add up and `u_v u_w = 0` otherwise; for three points `u_{s₀ s₁} = u₀ u₁`,
  `u_{s₁ s₀} = u₁ u₀` and these differ, and the longest permutation gives `u₀ u₁ u₀`.
* The `u_w` are linearly independent over `ℤ` and span the ring (`linearIndependent_ofPerm`,
  `span_range_ofPerm`): they form a basis, of `(m + 1)!` elements.
-/

namespace NilCoxeterRing

open Garside.Perm

variable {m : ℕ}

/-! ### The ring -/

/-- The nilCoxeter ring is the universal ring with elements `a i` such that `a i * a i = 0`,
`a i * a j * a i = a j * a i * a j` for `j = i + 1` and `a i * a j = a j * a i` for `i + 1 < j`:
there is exactly one ring homomorphism which sends each generator `u_i` to `a i`. -/
theorem existsUnique_ringHom {A : Type*} [Ring A] (a : Fin m → A) (hsq : ∀ i, a i * a i = 0)
    (hbraid : ∀ i j : Fin m, (i : ℕ) + 1 = j → a i * a j * a i = a j * a i * a j)
    (hcomm : ∀ i j : Fin m, (i : ℕ) + 1 < j → a i * a j = a j * a i) :
    ∃! f : NilCoxeterRing m →+* A, ∀ i, f (gen i) = a i := by
  refine ⟨lift a hsq hbraid hcomm, fun i => lift_gen a hsq hbraid hcomm i, fun f hf => ?_⟩
  refine RingQuot.ringQuot_ext (r := Rel m) f (lift a hsq hbraid hcomm) ?_
  have h : ((f.comp (RingQuot.mkRingHom (Rel m))).toIntAlgHom : FreeAlgebra ℤ (Fin m) →ₐ[ℤ] A) =
      (((lift a hsq hbraid hcomm).comp (RingQuot.mkRingHom (Rel m))).toIntAlgHom) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    exact (hf i).trans (lift_gen a hsq hbraid hcomm i).symm
  exact RingHom.ext fun x => DFunLike.congr_fun h x

/-- The generators satisfy the relations of the nilCoxeter ring, in the form used for lifts of
permutations: far generators commute and neighbouring ones satisfy the braid relation. -/
theorem braidRel_gen : BraidRel (gen : Fin m → NilCoxeterRing m) :=
  ⟨fun _ _ h => gen_comm (Or.inl (by omega)), fun _ _ h => gen_braid h⟩

/-- The nilCoxeter ring acts on the free abelian group on the permutations: the generator `u_i`
sends the basis vector of `v` to that of `v * s_i` if `v i < v (i + 1)` and to `0` otherwise. -/
noncomputable def permRep (m : ℕ) :
    NilCoxeterRing m →+* Module.End ℤ (Equiv.Perm (Fin (m + 1)) →₀ ℤ) :=
  lift NilCoxeter.ascentOp NilCoxeter.ascentOp_mul_self
    (fun _ _ h => NilCoxeter.ascentOp_braid h) fun _ _ h => NilCoxeter.ascentOp_comm (by omega)

/-- The action of a generator on the free abelian group on the permutations. -/
theorem permRep_gen (i : Fin m) (v : Equiv.Perm (Fin (m + 1))) :
    permRep m (gen i) (Finsupp.single v 1) =
      if v i.castSucc < v i.succ then Finsupp.single (v * adjSwap i) 1 else 0 := by
  rw [permRep, lift_gen, NilCoxeter.ascentOp_single]

/-- The nilCoxeter ring is not the zero ring. -/
theorem one_ne_zero' : (1 : NilCoxeterRing m) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => permRep m x (Finsupp.single 1 1)) h
  simp only [map_one, map_zero, Module.End.one_apply, LinearMap.zero_apply] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 h1)

/-- No generator of the nilCoxeter ring is a unit: its square is zero in a non-zero ring. -/
theorem not_isUnit_gen (i : Fin m) : ¬ IsUnit (gen i) := by
  intro h
  have h0 : gen i = 0 := by
    have := gen_mul_self i
    rwa [h.mul_right_eq_zero] at this
  rw [h0] at h
  exact one_ne_zero' (m := m) (isUnit_zero_iff.1 h).symm

/-- There is no ring homomorphism from the nilCoxeter ring to a non-zero ring which sends a
generator to `1`, as the homomorphism from the group ring of the symmetric group to `ℤ` does
with the elementary transpositions. -/
theorem not_exists_ringHom_gen_eq_one {A : Type*} [Ring A] [Nontrivial A] (i : Fin m) :
    ¬ ∃ f : NilCoxeterRing m →+* A, f (gen i) = 1 := by
  rintro ⟨f, hf⟩
  have h := congrArg f (gen_mul_self i)
  rw [map_mul, hf, mul_one, map_zero] at h
  exact one_ne_zero h

/-- The divided difference operators `∂_i f = (f - s_i f) / (x_i - x_{i+1})` on the polynomial
ring `ℤ[x₀, …, x_m]` realise the nilCoxeter ring: some ring homomorphism sends `u_i` to `∂_i`. -/
theorem exists_ringHom_demazure (m : ℕ) :
    ∃ f : NilCoxeterRing m →+* Module.End ℤ (MvPolynomial (Fin (m + 1)) ℤ),
      ∀ i : Fin m, f (gen i) = Soergel.demazure i.castSucc i.succ := by
  have hne (j : Fin m) : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  refine ⟨lift (fun i : Fin m => Soergel.demazure i.castSucc i.succ) (fun i => ?_)
    (fun i j h => ?_) (fun i j h => ?_), fun i => lift_gen _ _ _ _ i⟩
  · exact LinearMap.ext fun f => Soergel.demazure_demazure (hne i) f
  · have hk : j.castSucc = i.succ := Fin.ext (by simp [h])
    have hac : i.castSucc ≠ j.succ := fun e => by
      have := congrArg Fin.val e
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega
    refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply, hk]
    exact Soergel.demazure_braid (hne i) hac (hk ▸ hne j) f
  · refine LinearMap.ext fun f => ?_
    simp only [Module.End.mul_apply]
    refine Soergel.demazure_comm_of_disjoint (hne i) (hne j) ?_ ?_ ?_ ?_ f <;>
    · intro e
      have := congrArg Fin.val e
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega

/-! ### Reduced words -/

/-- A word of a permutation is a reduced word exactly when its number of letters is the number
of inversions of its permutation, the notion of reduced word used for lifts of permutations. -/
theorem isReducedWord_wordPerm_iff (l : List (Fin m)) :
    IsReducedWord (wordPerm l) l ↔ Garside.Perm.IsReduced l := by
  rw [isReducedWord_iff, Garside.Perm.IsReduced]
  exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩

/-- The number of factors of a reduced word of `w` is the number of inversions of `w`. -/
theorem IsReducedWord.length_eq {w : Equiv.Perm (Fin (m + 1))} {l : List (Fin m)}
    (h : IsReducedWord w l) : l.length = invCount w :=
  ((isReducedWord_iff w l).1 h).2

/-- The one-letter word `s_i` is a reduced word of the elementary transposition `s_i`. -/
theorem isReducedWord_adjSwap (i : Fin m) : IsReducedWord (adjSwap i) [i] :=
  (isReducedWord_iff _ _).2 ⟨by simp, by simp [invCount_adjSwap]⟩

/-- The word `s₀ s₀` is not a reduced word of the identity permutation of two points, although
its product is the identity: the empty word is shorter. -/
theorem not_isReducedWord_zero_zero :
    wordPerm [(0 : Fin 1), 0] = 1 ∧ ¬ IsReducedWord (1 : Equiv.Perm (Fin 2)) [0, 0] := by
  refine ⟨by simp, fun h => ?_⟩
  have := h.2 [] rfl
  simp at this

/-! ### The elements of permutations -/

/-- The element `u_w` does not depend on the reduced word: for every reduced word of `w`, the
product of the generators along the word is `u_w`. -/
theorem ofPerm_eq_prod {w : Equiv.Perm (Fin (m + 1))} {l : List (Fin m)}
    (h : IsReducedWord w l) : ofPerm w = (l.map gen).prod :=
  ((Exists.choose_spec (existsUnique_forall_prod_eq w)).1 l h).symm

/-- For a word whose length is the number of inversions of its permutation, the product of the
generators along the word is the element of its permutation. -/
theorem ofPerm_wordPerm {w : List (Fin m)} (hw : Garside.Perm.IsReduced w) :
    ofPerm (wordPerm w) = (w.map gen).prod :=
  ofPerm_eq_prod ((isReducedWord_iff _ _).2 ⟨rfl, hw.symm⟩)

/-- The element of the identity permutation is `1`. -/
theorem ofPerm_one : ofPerm (1 : Equiv.Perm (Fin (m + 1))) = 1 := by
  simpa using ofPerm_wordPerm (isReduced_nil (m := m))

/-- The element of the elementary transposition `s_i` is the generator `u_i`. -/
theorem ofPerm_adjSwap (i : Fin m) : ofPerm (adjSwap i) = gen i := by
  have hw : Garside.Perm.IsReduced [i] := by simp [Garside.Perm.IsReduced, invCount_adjSwap]
  simpa using ofPerm_wordPerm hw

/-- When the numbers of inversions of `v` and `w` add up to that of `v * w`, the element of the
product is the product of the elements. -/
theorem ofPerm_mul {v w : Equiv.Perm (Fin (m + 1))}
    (h : invCount (v * w) = invCount v + invCount w) : ofPerm (v * w) = ofPerm v * ofPerm w := by
  obtain ⟨wv, rfl, hv⟩ := exists_isReduced v
  obtain ⟨ww, rfl, hw⟩ := exists_isReduced w
  have hvw : Garside.Perm.IsReduced (wv ++ ww) := by
    rw [Garside.Perm.IsReduced, wordPerm_append, h, hv, hw, List.length_append]
  rw [← wordPerm_append, ofPerm_wordPerm hvw, ofPerm_wordPerm hv, ofPerm_wordPerm hw,
    List.map_append, List.prod_append]

/-- If `s_i * v` has fewer inversions than `v`, the generator `u_i` kills `u_v`. -/
theorem gen_mul_ofPerm_eq_zero {i : Fin m} {v : Equiv.Perm (Fin (m + 1))}
    (h : v⁻¹ i.succ < v⁻¹ i.castSucc) : gen i * ofPerm v = 0 := by
  have h1 := invCount_adjSwap_mul_of_gt h
  have h2 : v = adjSwap i * (adjSwap i * v) := (adjSwap_mul_cancel_left i v).symm
  have h3 : ofPerm v = gen i * ofPerm (adjSwap i * v) := by
    conv_lhs => rw [h2]
    rw [ofPerm_mul, ofPerm_adjSwap]
    rw [adjSwap_mul_cancel_left, invCount_adjSwap]
    omega
  rw [h3, ← mul_assoc, gen_mul_self, zero_mul]

/-- The product of the generators along a word whose length is not the number of inversions of
its permutation is zero. -/
theorem prod_map_gen_eq_zero_of_not_isReduced {w : List (Fin m)}
    (hw : ¬ Garside.Perm.IsReduced w) : (w.map gen).prod = 0 := by
  induction w with
  | nil => exact absurd isReduced_nil hw
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hr : Garside.Perm.IsReduced w
    · rw [← ofPerm_wordPerm hr]
      refine gen_mul_ofPerm_eq_zero ?_
      rcases lt_trichotomy ((wordPerm w)⁻¹ i.castSucc) ((wordPerm w)⁻¹ i.succ) with h | h | h
      · refine absurd ?_ hw
        rw [Garside.Perm.IsReduced, wordPerm_cons, invCount_adjSwap_mul_of_lt h, hr,
          List.length_cons]
      · simp [Fin.ext_iff] at h
      · exact h
    · rw [ih hr, mul_zero]

/-- The word must be reduced: the product of the generators along a word which is not a reduced
word of its permutation is zero. -/
theorem prod_map_gen_eq_zero {l : List (Fin m)} (hl : ¬ IsReducedWord (wordPerm l) l) :
    (l.map gen).prod = 0 :=
  prod_map_gen_eq_zero_of_not_isReduced fun h => hl ((isReducedWord_iff _ _).2 ⟨rfl, h.symm⟩)

/-- When the numbers of inversions of `v` and `w` do not add up to that of `v * w`, the product
of the elements of `v` and `w` is zero. -/
theorem ofPerm_mul_ofPerm_eq_zero {v w : Equiv.Perm (Fin (m + 1))}
    (h : invCount (v * w) ≠ invCount v + invCount w) : ofPerm v * ofPerm w = 0 := by
  obtain ⟨wv, rfl, hv⟩ := exists_isReduced v
  obtain ⟨ww, rfl, hw⟩ := exists_isReduced w
  rw [ofPerm_wordPerm hv, ofPerm_wordPerm hw, ← List.prod_append, ← List.map_append]
  refine prod_map_gen_eq_zero_of_not_isReduced fun hr => h ?_
  rw [← wordPerm_append, hr, hv, hw, List.length_append]

/-- In the action on the free abelian group on the permutations, `u_w` sends the basis vector of
the identity to the basis vector of `w⁻¹`. -/
theorem permRep_ofPerm_single_one (w : Equiv.Perm (Fin (m + 1))) :
    permRep m (ofPerm w) (Finsupp.single 1 1) = Finsupp.single w⁻¹ 1 := by
  obtain ⟨l, rfl, hl⟩ := exists_isReduced w
  rw [ofPerm_wordPerm hl, map_list_prod, List.map_map, ← NilCoxeter.prod_ascentOp_single_one hl]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  exact lift_gen _ _ _ _ i

/-- No element `u_w` is zero. -/
theorem ofPerm_ne_zero (w : Equiv.Perm (Fin (m + 1))) : ofPerm w ≠ 0 := by
  intro h
  have h1 := permRep_ofPerm_single_one w
  rw [h, map_zero, LinearMap.zero_apply] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 h1.symm)

/-- Different permutations have different elements. -/
theorem ofPerm_injective : Function.Injective (ofPerm : Equiv.Perm (Fin (m + 1)) → _) := by
  intro v w h
  have h1 := permRep_ofPerm_single_one v
  rw [h, permRep_ofPerm_single_one w] at h1
  exact inv_injective (Finsupp.single_left_injective one_ne_zero h1).symm

/-- No generator is zero. -/
theorem gen_ne_zero (i : Fin m) : gen i ≠ 0 := by
  rw [← ofPerm_adjSwap]
  exact ofPerm_ne_zero _

/-- Different generators are different elements. -/
theorem gen_injective : Function.Injective (gen : Fin m → NilCoxeterRing m) := by
  intro i j h
  rw [← ofPerm_adjSwap, ← ofPerm_adjSwap] at h
  have h1 := congrArg (fun v : Equiv.Perm (Fin (m + 1)) => v i.castSucc) (ofPerm_injective h)
  simp only [adjSwap_castSucc] at h1
  by_contra hij
  have h2 : ((adjSwap j i.castSucc : Fin (m + 1)) : ℕ) = i + 1 := by rw [← h1]; simp
  rw [adjSwap_val] at h2
  have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
  simp only [Fin.val_castSucc] at h2
  split_ifs at h2 <;> omega

/-- The elements `u_w` are linearly independent over `ℤ`. -/
theorem linearIndependent_ofPerm :
    LinearIndependent ℤ (ofPerm : Equiv.Perm (Fin (m + 1)) → NilCoxeterRing m) := by
  let φ : NilCoxeterRing m →ₗ[ℤ] (Equiv.Perm (Fin (m + 1)) →₀ ℤ) :=
    (LinearMap.applyₗ (Finsupp.single (1 : Equiv.Perm (Fin (m + 1))) (1 : ℤ))).comp
      (permRep m).toAddMonoidHom.toIntLinearMap
  refine LinearIndependent.of_comp φ ?_
  have h : (φ ∘ ofPerm) = fun w : Equiv.Perm (Fin (m + 1)) => Finsupp.single w⁻¹ (1 : ℤ) :=
    funext fun w => permRep_ofPerm_single_one w
  rw [h]
  exact (Finsupp.basisSingleOne (R := ℤ)).linearIndependent.comp _ inv_injective

/-- The generators generate the nilCoxeter ring as a ring. -/
theorem closure_range_gen : Subring.closure (Set.range (gen : Fin m → NilCoxeterRing m)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkRingHom_surjective (Rel m) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    have h : (algebraMap ℤ (FreeAlgebra ℤ (Fin m)) r) = (r : FreeAlgebra ℤ (Fin m)) := rfl
    rw [h, map_intCast]
    exact intCast_mem _ r
  | grade1 i => exact Subring.subset_closure ⟨i, rfl⟩
  | mul a b ha hb =>
    rw [map_mul]
    exact mul_mem ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-- The elements `u_w` span the nilCoxeter ring over `ℤ`; with their linear independence, they
form a basis of it. -/
theorem span_range_ofPerm :
    Submodule.span ℤ (Set.range (ofPerm : Equiv.Perm (Fin (m + 1)) → NilCoxeterRing m)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro x -
  have hx : x ∈ Subring.closure (Set.range (gen : Fin m → NilCoxeterRing m)) := by
    rw [closure_range_gen]
    trivial
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨adjSwap i, ofPerm_adjSwap i⟩
  | zero => exact zero_mem _
  | one => exact Submodule.subset_span ⟨1, ofPerm_one⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx
  | mul x y _ _ hx hy =>
    refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ Submodule.span ℤ _)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
      by_cases h : invCount (v * w) = invCount v + invCount w
      · exact Submodule.subset_span ⟨v * w, ofPerm_mul h⟩
      · rw [ofPerm_mul_ofPerm_eq_zero h]
        exact zero_mem _
    · intro b _
      rw [zero_mul]
      exact zero_mem _
    · intro a _
      rw [mul_zero]
      exact zero_mem _
    · intro a b c _ _ _ ha hb
      rw [add_mul]
      exact add_mem ha hb
    · intro a b c _ _ _ ha hb
      rw [mul_add]
      exact add_mem ha hb
    · intro r a b _ _ h
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r h
    · intro r a b _ _ h
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r h

/-! ### Three points -/

/-- The word `s₀ s₁` is a reduced word of its product, a permutation of three points. -/
theorem isReducedWord_zero_one : IsReducedWord (adjSwap (0 : Fin 2) * adjSwap 1) [0, 1] :=
  (isReducedWord_iff _ _).2 ⟨by decide, by decide⟩

/-- The word `s₁ s₀` is a reduced word of its product, a permutation of three points. -/
theorem isReducedWord_one_zero : IsReducedWord (adjSwap (1 : Fin 2) * adjSwap 0) [1, 0] :=
  (isReducedWord_iff _ _).2 ⟨by decide, by decide⟩

/-- The longest permutation of three points, which exchanges the two outer points, has the two
reduced words `s₀ s₁ s₀` and `s₁ s₀ s₁`. -/
theorem isReducedWord_swap_zero_two :
    IsReducedWord (Equiv.swap (0 : Fin 3) 2) [(0 : Fin 2), 1, 0] ∧
      IsReducedWord (Equiv.swap (0 : Fin 3) 2) [(1 : Fin 2), 0, 1] :=
  ⟨(isReducedWord_iff _ _).2 ⟨by decide, by decide⟩,
    (isReducedWord_iff _ _).2 ⟨by decide, by decide⟩⟩

/-- For three points, the element of `s₀ s₁` is `u₀ u₁`. -/
theorem ofPerm_adjSwap_zero_mul_adjSwap_one :
    ofPerm (adjSwap (0 : Fin 2) * adjSwap 1) = gen 0 * gen 1 := by
  simpa using ofPerm_eq_prod isReducedWord_zero_one

/-- For three points, the element of `s₁ s₀` is `u₁ u₀`. -/
theorem ofPerm_adjSwap_one_mul_adjSwap_zero :
    ofPerm (adjSwap (1 : Fin 2) * adjSwap 0) = gen 1 * gen 0 := by
  simpa using ofPerm_eq_prod isReducedWord_one_zero

/-- Neighbouring generators do not commute: for three points `u₀ u₁ ≠ u₁ u₀`. -/
theorem gen_mul_gen_ne : gen (0 : Fin 2) * gen 1 ≠ gen 1 * gen 0 := by
  rw [← ofPerm_adjSwap_zero_mul_adjSwap_one, ← ofPerm_adjSwap_one_mul_adjSwap_zero]
  intro h
  have h1 := ofPerm_injective h
  exact absurd h1 (by decide)

/-- For three points, the element of the longest permutation is `u₀ u₁ u₀`, and also
`u₁ u₀ u₁`, the products along its two reduced words. -/
theorem ofPerm_swap_zero_two :
    ofPerm (Equiv.swap (0 : Fin 3) 2) = gen 0 * gen 1 * gen 0 ∧
      ofPerm (Equiv.swap (0 : Fin 3) 2) = gen 1 * gen 0 * gen 1 := by
  refine ⟨?_, ?_⟩
  · simpa [mul_assoc] using ofPerm_eq_prod isReducedWord_swap_zero_two.1
  · simpa [mul_assoc] using ofPerm_eq_prod isReducedWord_swap_zero_two.2

/-- For two points the product `u₀ u₀` along the word `s₀ s₀`, which is not reduced, is zero,
although the permutation of this word is the identity, whose element is `1`. -/
theorem prod_map_gen_zero_zero :
    ((([(0 : Fin 1), 0]).map gen).prod : NilCoxeterRing 1) = 0 ∧
      ofPerm (wordPerm [(0 : Fin 1), 0]) = (1 : NilCoxeterRing 1) := by
  refine ⟨by simp [gen_mul_self], ?_⟩
  have h : wordPerm [(0 : Fin 1), 0] = 1 := by simp
  rw [h, ofPerm_one]

/-! ### The ring of the library -/

/-- The nilCoxeter ring is the ring `NilCoxeterAlgebra ℤ m`: some ring isomorphism sends each
generator `u_i` to the generator `NilCoxeterAlgebra.T ℤ i`. -/
theorem exists_ringEquiv_nilCoxeterAlgebra (m : ℕ) :
    ∃ e : NilCoxeterRing m ≃+* NilCoxeterAlgebra ℤ m, ∀ i, e (gen i) = NilCoxeterAlgebra.T ℤ i := by
  have hT : ∀ {x y : FreeAlgebra ℤ (Fin m)}, NilCoxeterAlgebra.Rel ℤ m x y →
      RingQuot.mkAlgHom ℤ (NilCoxeterAlgebra.Rel ℤ m) x =
        RingQuot.mkAlgHom ℤ (NilCoxeterAlgebra.Rel ℤ m) y :=
    fun h => RingQuot.mkAlgHom_rel ℤ h
  have hsq : ∀ i : Fin m, NilCoxeterAlgebra.T ℤ i * NilCoxeterAlgebra.T ℤ i = 0 := fun i => by
    have := hT (NilCoxeterAlgebra.Rel.sq (R := ℤ) i)
    rwa [map_mul, map_zero] at this
  have hbraid : ∀ i j : Fin m, (i : ℕ) + 1 = j → NilCoxeterAlgebra.T ℤ i *
      NilCoxeterAlgebra.T ℤ j * NilCoxeterAlgebra.T ℤ i =
        NilCoxeterAlgebra.T ℤ j * NilCoxeterAlgebra.T ℤ i * NilCoxeterAlgebra.T ℤ j :=
    fun i j h => by
      have := hT (NilCoxeterAlgebra.Rel.braid (R := ℤ) i j h.symm)
      rwa [map_mul, map_mul, map_mul, map_mul] at this
  have hcomm : ∀ i j : Fin m, (i : ℕ) + 1 < j → NilCoxeterAlgebra.T ℤ i *
      NilCoxeterAlgebra.T ℤ j = NilCoxeterAlgebra.T ℤ j * NilCoxeterAlgebra.T ℤ i :=
    fun i j h => by
      have := hT (NilCoxeterAlgebra.Rel.comm (R := ℤ) i j h)
      rwa [map_mul, map_mul] at this
  let f : NilCoxeterRing m →+* NilCoxeterAlgebra ℤ m :=
    lift (fun i => NilCoxeterAlgebra.T ℤ i) hsq hbraid hcomm
  let g : NilCoxeterAlgebra ℤ m →ₐ[ℤ] NilCoxeterRing m :=
    RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ (gen : Fin m → NilCoxeterRing m), by
      rintro _ _ (⟨i⟩ | ⟨i, j, h⟩ | ⟨i, j, h⟩)
      · simpa using gen_mul_self i
      · simpa using gen_comm (Or.inl h)
      · simpa using gen_braid (by omega : (i : ℕ) + 1 = j)⟩
  have hg : ∀ i, g (NilCoxeterAlgebra.T ℤ i) = gen i := fun i => by
    simp [g, NilCoxeterAlgebra.T]
  have hf : ∀ i, f (gen i) = NilCoxeterAlgebra.T ℤ i := fun i => lift_gen _ _ _ _ i
  have hgf : (g : NilCoxeterAlgebra ℤ m →+* NilCoxeterRing m).comp f = RingHom.id _ := by
    obtain ⟨k, -, hk⟩ := existsUnique_ringHom (gen : Fin m → NilCoxeterRing m) gen_mul_self
      (fun _ _ h => gen_braid h) (fun _ _ h => gen_comm (Or.inl h))
    rw [hk ((g : NilCoxeterAlgebra ℤ m →+* NilCoxeterRing m).comp f) fun i => by
      simp [hf, hg], hk (RingHom.id _) fun i => rfl]
  have hfg : (f.comp (g : NilCoxeterAlgebra ℤ m →+* NilCoxeterRing m)).toIntAlgHom =
      AlgHom.id ℤ (NilCoxeterAlgebra ℤ m) := by
    refine RingQuot.ringQuot_ext' ℤ _ _ ?_
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    show f (g (NilCoxeterAlgebra.T ℤ i)) = NilCoxeterAlgebra.T ℤ i
    rw [hg, hf]
  exact ⟨RingEquiv.ofRingHom f (g : NilCoxeterAlgebra ℤ m →+* NilCoxeterRing m)
    (RingHom.ext fun x => DFunLike.congr_fun hfg x) hgf, hf⟩

end NilCoxeterRing
