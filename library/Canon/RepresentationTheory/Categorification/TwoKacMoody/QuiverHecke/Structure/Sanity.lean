import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke.Structure
import Canon.Lemmas.ComplementaryLemmas.NilHecke.ColourBlock
import Canon.Lemmas.ComplementaryLemmas.NilHecke.ThreeStrands
import Mathlib.Data.List.OfFn

noncomputable section

open MvPolynomial FreeAlgebra QuiverHecke CategoryTheory

namespace QuiverHecke.StructureSanity

variable {k : Type*} [CommRing k] {I : Type*} {n : ℕ}

/-- The quotient map onto `Hull Q n ∅`. -/
abbrev mk (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n : ℕ) :
    FreeAlgebra k (Gen I n) →ₐ[k] Hull Q n ∅ := RingQuot.mkAlgHom k _

/-- `mk` on a generator is `Hull.gen`. -/
theorem mk_ι (Q : Matrix I I (MvPolynomial (Fin 2) k)) (g : Gen I n) :
    mk Q n (ι k g) = Hull.gen Q n ∅ g := rfl

/-- A relation of `Rel Q` holds in `Hull Q n ∅`. -/
theorem rel {Q : Matrix I I (MvPolynomial (Fin 2) k)} {a b : FreeAlgebra k (Gen I n)}
    (h : Rel Q a b) : mk Q n a = mk Q n b :=
  RingQuot.mkAlgHom_rel k (Or.inl h)

/-- `1_ν² = 1_ν`. -/
theorem idem_sq (Q : Matrix I I (MvPolynomial (Fin 2) k)) (ν : Fin n → I) :
    Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.idem ν) = Hull.gen Q n ∅ (.idem ν) := by
  have h := rel (Rel.idem (Q := Q) ν ν)
  rw [map_mul, if_pos rfl, mk_ι] at h
  exact h

/-- `1_ν 1_ν' = 0` for `ν ≠ ν'`. -/
theorem idem_mul_idem_ne (Q : Matrix I I (MvPolynomial (Fin 2) k)) {ν ν' : Fin n → I}
    (hν : ν ≠ ν') : Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.idem ν') = 0 := by
  have h := rel (Rel.idem (Q := Q) ν ν')
  rw [map_mul, if_neg hν, map_zero, mk_ι, mk_ι] at h
  exact h

/-- `τ_{i,ν} = 1_{s_i ν} τ_{i,ν} 1_ν`. -/
theorem cross_eq (Q : Matrix I I (MvPolynomial (Fin 2) k)) (i : Fin (n - 1)) (ν : Fin n → I) :
    Hull.gen Q n ∅ (.cross i ν) =
      Hull.gen Q n ∅ (.idem (ν ∘ sw i)) * Hull.gen Q n ∅ (.cross i ν) *
        Hull.gen Q n ∅ (.idem ν) := by
  have h := rel (Rel.cross (Q := Q) i ν)
  simp only [map_mul, mk_ι] at h
  exact h

/-- `x_{a,ν} = 1_ν x_{a,ν} 1_ν`. -/
theorem dot_eq (Q : Matrix I I (MvPolynomial (Fin 2) k)) (a : Fin n) (ν : Fin n → I) :
    Hull.gen Q n ∅ (.dot a ν) =
      Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.dot a ν) * Hull.gen Q n ∅ (.idem ν) := by
  have h := rel (Rel.dot (Q := Q) a ν)
  simp only [map_mul, mk_ι] at h
  exact h

/-- `s_i s_i ν = ν`. -/
theorem comp_sw_sw (ν : Fin n → I) (i : Fin (n - 1)) : (ν ∘ ⇑(sw i)) ∘ ⇑(sw i) = ν := by
  funext a; simp [sw]

/-- `a = e' a e` and `e² = e` give `a e = a`. -/
theorem mul_idem_of_eq {A : Type*} [Semigroup A] {a e e' : A} (he : e * e = e)
    (h : a = e' * a * e) : a * e = a :=
  calc a * e = e' * a * e * e := by rw [← h]
    _ = e' * a * e := by simp only [mul_assoc, he]
    _ = a := h.symm

/-- `a = e' a e` and `e'² = e'` give `e' a = a`. -/
theorem idem_mul_of_eq {A : Type*} [Semigroup A] {a e e' : A} (he : e' * e' = e')
    (h : a = e' * a * e) : e' * a = a :=
  calc e' * a = e' * (e' * a * e) := by rw [← h]
    _ = e' * a * e := by simp only [← mul_assoc, he]
    _ = a := h.symm

/-- `1_ν ∈ R_n`. Catalogue: qt-con-the-polynomial-ring-r-n-with-coloured-idempotents. -/
theorem colouredIdem_mem [DecidableEq I] (ν : Fin n → I) :
    colouredIdem k ν ∈ colouredPolynomial k I n :=
  NonUnitalAlgebra.subset_adjoin k ⟨ν, fun _ h => Pi.single_eq_of_ne h 1⟩

/-- `x_a 1_ν ∈ R_n`: the polynomial variables are in `R_n`.
Catalogue: qt-con-the-polynomial-ring-r-n-with-coloured-idempotents. -/
theorem X_mem_colouredPolynomial [DecidableEq I] (ν : Fin n → I) (a : Fin n) :
    (Pi.single ν (X a) : (Fin n → I) → MvPolynomial (Fin n) k) ∈ colouredPolynomial k I n :=
  NonUnitalAlgebra.subset_adjoin k ⟨ν, fun _ h => Pi.single_eq_of_ne h _⟩

/-- `1_ν 1_ν' = 0` for `ν ≠ ν'`.
Catalogue: qt-con-the-polynomial-ring-r-n-with-coloured-idempotents. -/
theorem colouredIdem_mul_ne [DecidableEq I] {ν ν' : Fin n → I} (h : ν ≠ ν') :
    colouredIdem k ν * colouredIdem k ν' = 0 := by
  funext μ
  simp only [colouredIdem, Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
  split_ifs with h1 h2 <;> simp_all

/-- `R_n` is not unitary for `I = ℕ`, `n = 1`: `1 = Σ_ν 1_ν` is not finitely supported.
Catalogue: qt-con-the-polynomial-ring-r-n-with-coloured-idempotents. -/
theorem one_not_mem_colouredPolynomial :
    (1 : (Fin 1 → ℕ) → MvPolynomial (Fin 1) ℤ) ∉ colouredPolynomial ℤ ℕ 1 := by
  intro h1
  have key : ∀ f ∈ colouredPolynomial ℤ ℕ 1, {ν | f ν ≠ 0}.Finite := by
    intro f hf
    induction hf using NonUnitalAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨ν, hν⟩ := hx
      refine (Set.finite_singleton ν).subset fun μ hμ => ?_
      simp only [Set.mem_ofPred_eq] at hμ
      by_contra h
      exact hμ (hν μ h)
    | add x y _ _ hx hy =>
      refine (hx.union hy).subset fun μ hμ => ?_
      simp only [Set.mem_ofPred_eq, Pi.add_apply] at hμ
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hμ (by rw [h.1, h.2, add_zero])
    | zero => simp
    | mul x y _ _ hx _ =>
      refine hx.subset fun μ hμ => ?_
      simp only [Set.mem_ofPred_eq, Pi.mul_apply] at hμ ⊢
      exact left_ne_zero_of_mul hμ
    | smul r x _ hx =>
      refine hx.subset fun μ hμ => ?_
      simp only [Set.mem_ofPred_eq, Pi.smul_apply] at hμ ⊢
      exact right_ne_zero_of_smul hμ
  exact Set.infinite_of_injective_forall_mem (f := fun m : ℕ => fun _ : Fin 1 => m)
    (fun a b h => congrFun h 0) (fun m => by simp) (key 1 h1)

open scoped QuiverHecke.ColourAction

/-- `w (P 1_ν) = w(P) 1_{w(ν)}`, `w(ν) = ν ∘ w⁻¹`.
Catalogue: qt-con-the-smash-product-algebra-a-n-i. -/
theorem smul_single [DecidableEq I] (w : Equiv.Perm (Fin n)) (ν : Fin n → I)
    (p : MvPolynomial (Fin n) k) :
    w • (Pi.single ν p : (Fin n → I) → MvPolynomial (Fin n) k) =
      Pi.single (ν ∘ ⇑w⁻¹) (rename w p) := by
  funext μ
  change rename w ((Pi.single ν p : (Fin n → I) → MvPolynomial (Fin n) k) (μ ∘ w)) = _
  have e : μ ∘ ⇑w = ν ↔ μ = ν ∘ ⇑w⁻¹ :=
    ⟨fun h => by rw [← h]; funext a; simp, fun h => by rw [h]; funext a; simp⟩
  simp only [Pi.single_apply, e]
  split_ifs <;> simp

/-- In `A_2(Bool)`: `s · 1_{(T,F)} = 1_{(F,T)} · s`.
Catalogue: qt-con-the-smash-product-algebra-a-n-i. -/
theorem single_swap_mul_idem :
    (SkewMonoidAlgebra.single (Equiv.swap 0 1) 1 *
        SkewMonoidAlgebra.single 1 (colouredIdem ℤ ![true, false]) :
      SkewMonoidAlgebra ((Fin 2 → Bool) → MvPolynomial (Fin 2) ℤ) (Equiv.Perm (Fin 2))) =
      SkewMonoidAlgebra.single (Equiv.swap 0 1) (colouredIdem ℤ ![false, true]) := by
  have hν : ![true, false] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹ = ![false, true] := by
    funext a; fin_cases a <;> decide
  rw [SkewMonoidAlgebra.single_mul_single, mul_one, one_mul]
  simp only [colouredIdem, smul_single, map_one, hν]

/-- In `A_2(Bool)`: `s · x_1 1_{(T,F)} = x_2 1_{(F,T)} · s`.
Catalogue: qt-con-the-smash-product-algebra-a-n-i. -/
theorem single_swap_mul_X :
    (SkewMonoidAlgebra.single (Equiv.swap 0 1) 1 *
        SkewMonoidAlgebra.single 1 (Pi.single ![true, false] (X 0)) :
      SkewMonoidAlgebra ((Fin 2 → Bool) → MvPolynomial (Fin 2) ℤ) (Equiv.Perm (Fin 2))) =
      SkewMonoidAlgebra.single (Equiv.swap 0 1) (Pi.single ![false, true] (X 1)) := by
  have hν : ![true, false] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹ = ![false, true] := by
    funext a; fin_cases a <;> decide
  rw [SkewMonoidAlgebra.single_mul_single, mul_one, one_mul]
  simp only [smul_single, rename_X, Equiv.swap_apply_left, hν]

/-- `1_ν w ∈ A_n(I)`. Catalogue: qt-con-the-smash-product-algebra-a-n-i. -/
theorem single_mem_smashProduct [DecidableEq I] (w : Equiv.Perm (Fin n)) (ν : Fin n → I) :
    SkewMonoidAlgebra.single w (colouredIdem k ν) ∈ smashProduct k I n :=
  NonUnitalSubring.subset_closure ⟨w, colouredIdem k ν, colouredIdem_mem ν, rfl⟩

/-- `A_1(ℕ)` is not unitary: `1 = 1 · id` has coefficient `1 ∉ R_1`.
Catalogue: qt-con-the-smash-product-algebra-a-n-i. -/
theorem one_not_mem_smashProduct :
    (1 : SkewMonoidAlgebra ((Fin 1 → ℕ) → MvPolynomial (Fin 1) ℤ) (Equiv.Perm (Fin 1))) ∉
      smashProduct ℤ ℕ 1 := by
  have hs : ∀ x : SkewMonoidAlgebra ((Fin 1 → ℕ) → MvPolynomial (Fin 1) ℤ) (Equiv.Perm (Fin 1)),
      x = SkewMonoidAlgebra.single 1 (x.coeff 1) := fun x => by
    refine SkewMonoidAlgebra.ext fun w => ?_
    rw [Subsingleton.elim w 1, SkewMonoidAlgebra.coeff_single_apply, if_pos rfl]
  have key : ∀ x ∈ smashProduct ℤ ℕ 1, x.coeff 1 ∈ colouredPolynomial ℤ ℕ 1 := by
    intro x hx
    induction hx using NonUnitalSubring.closure_induction with
    | mem x hx =>
      obtain ⟨w, f, hf, rfl⟩ := hx
      rw [Subsingleton.elim w 1, SkewMonoidAlgebra.coeff_single_apply, if_pos rfl]
      exact hf
    | zero => exact zero_mem _
    | add x y _ _ hx hy =>
      rw [SkewMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact add_mem hx hy
    | neg x _ hx =>
      rw [SkewMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
      exact neg_mem hx
    | mul x y _ _ hx hy =>
      rw [hs x, hs y, SkewMonoidAlgebra.single_mul_single, one_smul, mul_one,
        SkewMonoidAlgebra.coeff_single_apply, if_pos rfl]
      exact mul_mem hx hy
  intro h1
  have h := key 1 h1
  rw [SkewMonoidAlgebra.coeff_one, Finsupp.single_eq_same] at h
  exact one_not_mem_colouredPolynomial h

/-- `1_ν ∈ 1_ν H 1_ν`. -/
def idemElt (Q : Matrix I I (MvPolynomial (Fin 2) k)) (ν : Fin n → I) : truncation Q n ν ν :=
  ⟨Hull.gen Q n ∅ (.idem ν), Hull.gen Q n ∅ (.idem ν), by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, idem_sq]⟩

/-- `x_i 1_ν = x_{i,ν}`. Catalogue: qt-not-shorthand-for-idempotent-truncated-elements-of-h-n-q. -/
theorem leftMul_dot_idem (Q : Matrix I I (MvPolynomial (Fin 2) k)) (i : Fin n) (ν : Fin n → I) :
    leftMul (.dot i) (idemElt Q ν) = Hull.gen Q n ∅ (.dot i ν) :=
  mul_idem_of_eq (idem_sq Q ν) (dot_eq Q i ν)

/-- `τ_i 1_ν = τ_{i,ν}`. Catalogue: qt-not-shorthand-for-idempotent-truncated-elements-of-h-n-q. -/
theorem leftMul_cross_idem (Q : Matrix I I (MvPolynomial (Fin 2) k)) (i : Fin (n - 1))
    (ν : Fin n → I) : leftMul (.cross i) (idemElt Q ν) = Hull.gen Q n ∅ (.cross i ν) :=
  mul_idem_of_eq (idem_sq Q ν) (cross_eq Q i ν)

/-- `1_ν x_i = x_{i,ν}`. Catalogue: qt-not-shorthand-for-idempotent-truncated-elements-of-h-n-q. -/
theorem dotRight_idem (Q : Matrix I I (MvPolynomial (Fin 2) k)) (i : Fin n) (ν : Fin n → I) :
    dotRight i (idemElt Q ν) = Hull.gen Q n ∅ (.dot i ν) :=
  idem_mul_of_eq (idem_sq Q ν) (dot_eq Q i ν)

/-- `1_ν τ_i = τ_{i,s_i ν}`, the `τ_i` ending at `ν`.
Catalogue: qt-not-shorthand-for-idempotent-truncated-elements-of-h-n-q. -/
theorem crossRight_idem (Q : Matrix I I (MvPolynomial (Fin 2) k)) (i : Fin (n - 1))
    (ν : Fin n → I) : crossRight i (idemElt Q ν) = Hull.gen Q n ∅ (.cross i (ν ∘ sw i)) := by
  have h := cross_eq Q i (ν ∘ sw i)
  rw [comp_sw_sw] at h
  exact idem_mul_of_eq (idem_sq Q ν) h

/-- The element of `Hull` underlying a morphism. -/
def homVal {Q : Matrix I I (MvPolynomial (Fin 2) k)} {X Y : Cat Q n} (f : X ⟶ Y) : Hull Q n ∅ :=
  Subtype.val (p := fun a => a ∈ truncation Q n Y.seq X.seq) f

/-- `τ_{i,ν}` is a morphism `ν → s_i(ν)`. Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
theorem cross_hom (Q : Matrix I I (MvPolynomial (Fin 2) k)) (i : Fin (n - 1)) (ν : Fin n → I) :
    ∃ f : (⟨ν⟩ : Cat Q n) ⟶ ⟨ν ∘ sw i⟩, homVal f = Hull.gen Q n ∅ (.cross i ν) :=
  ⟨(⟨Hull.gen Q n ∅ (.cross i ν), Hull.gen Q n ∅ (.cross i ν), by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      ← mul_assoc]
    exact (cross_eq Q i ν).symm⟩ : truncation Q n (ν ∘ sw i) ν), rfl⟩

/-- `id_ν · 1_ν' = 0` for `ν ≠ ν'`: the identity of `ν` is `1_ν`, not `1`.
Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
theorem id_mul_idem_ne (Q : Matrix I I (MvPolynomial (Fin 2) k)) {ν ν' : Fin n → I}
    (hν : ν ≠ ν') : homVal (𝟙 (⟨ν⟩ : Cat Q n)) * Hull.gen Q n ∅ (.idem ν') = 0 :=
  idem_mul_idem_ne Q hν

/-- For `Q = 0`: `τ_{i,ν} ≫ τ_{i,s_i ν} = Q_{ν_i ν_{i+1}}(x_i, x_{i+1}) 1_ν = 0`.
Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
theorem cross_comp_cross_zero (i : Fin (n - 1)) (ν : Fin n → I) :
    homVal ((cross_hom (0 : Matrix I I (MvPolynomial (Fin 2) k)) i ν).choose ≫
      (cross_hom 0 i (ν ∘ sw i)).choose) = 0 := by
  show homVal (cross_hom (0 : Matrix I I (MvPolynomial (Fin 2) k)) i (ν ∘ sw i)).choose *
    homVal (cross_hom (0 : Matrix I I (MvPolynomial (Fin 2) k)) i ν).choose = 0
  rw [(cross_hom (0 : Matrix I I (MvPolynomial (Fin 2) k)) i (ν ∘ sw i)).choose_spec,
    (cross_hom (0 : Matrix I I (MvPolynomial (Fin 2) k)) i ν).choose_spec]
  have h := rel (Rel.quad (Q := (0 : Matrix I I (MvPolynomial (Fin 2) k))) i ν)
  simp only [map_mul, mk_ι, evalMul, Matrix.zero_apply, MvPolynomial.support_zero,
    Finset.sum_empty, map_zero] at h
  exact h

/-- `H_n(Q)` is `k`-linear, with sums and scalars those of `Hull`:
`(r • f + g) ≫ h = r • (h f) + h g`. Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
theorem homVal_smul_add_comp {Q : Matrix I I (MvPolynomial (Fin 2) k)} {X Y Z : Cat Q n} (r : k)
    (f g : X ⟶ Y) (h : Y ⟶ Z) :
    homVal ((r • f + g) ≫ h) = r • (homVal h * homVal f) + homVal h * homVal g := by
  rw [Preadditive.add_comp, Linear.smul_comp]
  rfl

/-- Every `w ∈ Sₙ` is a product of the `s_i = sw i`. -/
theorem exists_word (w : Equiv.Perm (Fin n)) : ∃ l : List (Fin (n - 1)), (l.map sw).prod = w := by
  cases n with
  | zero => exact ⟨[], Subsingleton.elim _ _⟩
  | succ m =>
    have hw : w ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top w
    induction hw using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨[i], by rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨l, hl⟩ := hx
      obtain ⟨l', hl'⟩ := hy
      exact ⟨l ++ l', by rw [List.map_append, List.prod_append, hl, hl']⟩

/-- A choice `J` of minimal words exists (so the statements over all `J` are not vacuous).
Catalogue: qt-con-the-pbw-type-spanning-set-s-of-h-n-q. -/
theorem nonempty_minimalWords (n : ℕ) : Nonempty (MinimalWords n) := by
  classical
  have h : ∀ w : Equiv.Perm (Fin n),
      ∃ m, ∃ l : List (Fin (n - 1)), l.length = m ∧ (l.map sw).prod = w := fun w =>
    let ⟨l, hl⟩ := exists_word w
    ⟨l.length, l, rfl, hl⟩
  refine ⟨⟨fun w => (Nat.find_spec (h w)).choose, fun w => (Nat.find_spec (h w)).choose_spec.2,
    fun w l hl => ?_⟩⟩
  rw [(Nat.find_spec (h w)).choose_spec.1]
  exact Nat.find_min' (h w) ⟨l, rfl, hl⟩

/-- For `n = m + 1`, `s_i` is the Coxeter generator `Equiv.Perm.coxeterGen m i` and the chosen
words have length `ℓ(w) = Equiv.Perm.coxeterLength m w`.
Catalogue: qt-con-the-pbw-type-spanning-set-s-of-h-n-q. -/
theorem length_word_eq_coxeterLength {m : ℕ} (J : MinimalWords (m + 1))
    (w : Equiv.Perm (Fin (m + 1))) : (J.word w).length = Equiv.Perm.coxeterLength m w := by
  have hmem : (J.word w).length ∈ {len | ∃ l : List (Fin m), l.length = len ∧
      (l.map (Equiv.Perm.coxeterGen m)).prod = w} := ⟨J.word w, rfl, J.prod_eq w⟩
  obtain ⟨l, hl, hp⟩ := Nat.sInf_mem ⟨_, hmem⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  rw [Equiv.Perm.coxeterLength, ← hl]
  exact J.minimal w l hp

/-- For `n = m + 1` the chosen words are reduced words (`Equiv.Perm.IsReducedWord`).
Catalogue: qt-con-the-pbw-type-spanning-set-s-of-h-n-q. -/
theorem isReducedWord_word {m : ℕ} (J : MinimalWords (m + 1)) (w : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm.IsReducedWord m (J.word w) := by
  show Equiv.Perm.coxeterLength m ((J.word w).map (Equiv.Perm.coxeterGen m)).prod =
    (J.word w).length
  rw [show ((J.word w).map (Equiv.Perm.coxeterGen m)).prod = w from J.prod_eq w,
    length_word_eq_coxeterLength]

/-- `1_ν ∈ S` (`w = 1`, `a = 0`). Catalogue: qt-con-the-pbw-type-spanning-set-s-of-h-n-q. -/
theorem idem_mem_pbw (Q : Matrix I I (MvPolynomial (Fin 2) k)) (J : MinimalWords n)
    (ν : Fin n → I) : Hull.gen Q n ∅ (.idem ν) ∈ Set.range (pbw Q J) := by
  have hw : J.word 1 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (J.minimal 1 [] rfl))
  refine ⟨(1, 0, ν), ?_⟩
  simp only [pbw, hw, List.foldr_nil, Pi.zero_apply, pow_zero, List.ofFn_const,
    List.prod_replicate, one_pow, mul_one]

/-- `τ_{1,ν} ∈ S` for two strands, whatever `J`.
Catalogue: qt-con-the-pbw-type-spanning-set-s-of-h-n-q. -/
theorem cross_mem_pbw (Q : Matrix I I (MvPolynomial (Fin 2) k)) (J : MinimalWords 2)
    (ν : Fin 2 → I) : Hull.gen Q 2 ∅ (.cross 0 ν) ∈ Set.range (pbw Q J) := by
  have hw : J.word (sw 0) = [0] := by
    have h1 := J.prod_eq (sw 0)
    have h2 := J.minimal (sw 0) [0] (by simp)
    match J.word (sw 0), h1, h2 with
    | [], h1, _ => exact absurd (congrArg (· 0) h1) (by decide)
    | [⟨0, _⟩], _, _ => rfl
    | [⟨_ + 1, hi⟩], _, _ => exact absurd hi (by omega)
    | _ :: _ :: _, _, h2 => simp at h2
  refine ⟨(sw 0, 0, ν), ?_⟩
  simp only [pbw, hw, List.foldr_cons, List.foldr_nil, Pi.zero_apply, pow_zero, List.ofFn_const,
    List.prod_replicate, one_pow, mul_one]
  exact mul_idem_of_eq (idem_sq Q ν) (cross_eq Q 0 ν)

/-- `F_d ⊆ F_{d+1}`. Catalogue: qt-con-filtration-of-the-quiver-hecke-algebra. -/
theorem filtration_mono (Q : Matrix I I (MvPolynomial (Fin 2) k)) (d : ℕ) :
    filtration Q n d ≤ filtration Q n (d + 1) :=
  Submodule.span_mono fun _ hy => by
    obtain ⟨l, hl, hc, rfl⟩ := hy
    exact ⟨l, hl, hc.trans d.le_succ, rfl⟩

/-- `x_{a,ν} ∈ F_0`. Catalogue: qt-con-filtration-of-the-quiver-hecke-algebra. -/
theorem dot_mem_filtration_zero (Q : Matrix I I (MvPolynomial (Fin 2) k)) (a : Fin n)
    (ν : Fin n → I) : Hull.gen Q n ∅ (.dot a ν) ∈ filtration Q n 0 :=
  Submodule.subset_span ⟨[.dot a ν], by simp, by simp, by simp⟩

/-- `τ_{i,ν} ∈ F_1`. Catalogue: qt-con-filtration-of-the-quiver-hecke-algebra. -/
theorem cross_mem_filtration_one (Q : Matrix I I (MvPolynomial (Fin 2) k)) (i : Fin (n - 1))
    (ν : Fin n → I) : Hull.gen Q n ∅ (.cross i ν) ∈ filtration Q n 1 :=
  Submodule.subset_span ⟨[.cross i ν], by simp, by simp, by simp⟩

/-- `F_d ⊆ H_n(Q)` (the unit of `Hull` is not in `F_0`'s generating words).
Catalogue: qt-con-filtration-of-the-quiver-hecke-algebra. -/
theorem filtration_le_algebra (Q : Matrix I I (MvPolynomial (Fin 2) k)) (d : ℕ) :
    ∀ y ∈ filtration Q n d, y ∈ algebra Q n := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, -, rfl⟩ := hx
    obtain ⟨g, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    induction l generalizing g with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact NonUnitalAlgebra.subset_adjoin k ⟨g, rfl⟩
    | cons h t ih =>
      rw [List.map_cons, List.prod_cons]
      exact mul_mem (NonUnitalAlgebra.subset_adjoin k ⟨g, rfl⟩) (ih h (List.cons_ne_nil _ _))
  | zero => exact zero_mem _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | smul r _ _ hx => exact SMulMemClass.smul_mem r hx

/-- `a = 1_ν a 1_ν` and `b = 1_μ b 1_μ` give `ab = 1_ρ (ab) 1_ρ` for some `ρ`. -/
theorem exists_idem_sandwich_mul (Q : Matrix I I (MvPolynomial (Fin 2) k)) {a b : Hull Q n ∅}
    {ν μ : Fin n → I}
    (ha : a = Hull.gen Q n ∅ (.idem ν) * a * Hull.gen Q n ∅ (.idem ν))
    (hb : b = Hull.gen Q n ∅ (.idem μ) * b * Hull.gen Q n ∅ (.idem μ)) :
    ∃ ρ, a * b = Hull.gen Q n ∅ (.idem ρ) * (a * b) * Hull.gen Q n ∅ (.idem ρ) := by
  by_cases h : ν = μ
  · subst h
    refine ⟨ν, ?_⟩
    calc a * b = (Hull.gen Q n ∅ (.idem ν) * a) * (b * Hull.gen Q n ∅ (.idem ν)) := by
          rw [idem_mul_of_eq (idem_sq Q ν) ha, mul_idem_of_eq (idem_sq Q ν) hb]
      _ = _ := by simp only [mul_assoc]
  · refine ⟨ν, ?_⟩
    have h0 : a * b = 0 := by
      rw [← mul_idem_of_eq (idem_sq Q ν) ha, ← idem_mul_of_eq (idem_sq Q μ) hb, mul_assoc,
        ← mul_assoc (Hull.gen Q n ∅ (.idem ν)), idem_mul_idem_ne Q h, zero_mul, mul_zero]
    rw [h0, mul_zero, zero_mul]

/-- A generator other than `τ` is `1_ν g 1_ν` for some `ν`. -/
theorem exists_idem_sandwich_gen (Q : Matrix I I (MvPolynomial (Fin 2) k)) (g : Gen I n)
    (hg : ¬ (g matches .cross _ _) = true) : ∃ ν, Hull.gen Q n ∅ g =
      Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ g * Hull.gen Q n ∅ (.idem ν) :=
  match g, hg with
  | .idem ν, _ => ⟨ν, by rw [idem_sq, idem_sq]⟩
  | .dot a ν, _ => ⟨ν, dot_eq Q a ν⟩

/-- A nonempty word without `τ` is `1_ν (word) 1_ν` for some `ν`. -/
theorem exists_idem_sandwich_word (Q : Matrix I I (MvPolynomial (Fin 2) k)) (g : Gen I n)
    (t : List (Gen I n)) (hl : ∀ x ∈ g :: t, ¬ (x matches .cross _ _) = true) :
    ∃ ν, ((g :: t).map (Hull.gen Q n ∅)).prod =
      Hull.gen Q n ∅ (.idem ν) * ((g :: t).map (Hull.gen Q n ∅)).prod *
        Hull.gen Q n ∅ (.idem ν) := by
  have hg := exists_idem_sandwich_gen Q g (hl g (List.mem_cons_self ..))
  induction t generalizing g with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact hg
  | cons h t ih =>
    obtain ⟨ν, hν⟩ := hg
    obtain ⟨μ, hμ⟩ := ih h (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (exists_idem_sandwich_gen Q h (hl h (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    rw [List.map_cons, List.prod_cons]
    exact exists_idem_sandwich_mul Q hν hμ

/-- `F_0` is block-diagonal: `1_μ y 1_{μ'} = 0` for `y ∈ F_0`, `μ ≠ μ'` (whereas
`τ_{i,ν} = 1_{s_i ν} τ_{i,ν} 1_ν ∈ F_1`).
Catalogue: qt-con-filtration-of-the-quiver-hecke-algebra. -/
theorem idem_mul_mul_idem_eq_zero_of_mem_filtration_zero
    (Q : Matrix I I (MvPolynomial (Fin 2) k)) {μ μ' : Fin n → I} (hμ : μ ≠ μ')
    {y : Hull Q n ∅} (hy : y ∈ filtration Q n 0) :
    Hull.gen Q n ∅ (.idem μ) * y * Hull.gen Q n ∅ (.idem μ') = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, hc, rfl⟩ := hx
    obtain ⟨g, t, rfl⟩ := List.exists_cons_of_ne_nil hl
    obtain ⟨ν, hν⟩ := exists_idem_sandwich_word Q g t
      (List.countP_eq_zero.mp (Nat.le_zero.mp hc))
    rw [hν]
    by_cases h : μ = ν
    · subst h
      simp only [mul_assoc, idem_mul_idem_ne Q hμ, mul_zero]
    · simp only [← mul_assoc, idem_mul_idem_ne Q h, zero_mul]
  | zero => rw [mul_zero, zero_mul]
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
  | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx, smul_zero]

/-- `Q_{12} = u`, `Q_{21} = v`. -/
def quv : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ) := !![0, X 0; X 1, 0]

/-- `Q_{12} = Q_{21} = u`. -/
def quu : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ) := !![0, X 0; X 0, 0]

/-- `Q_{12} = u`, `Q_{21} = v` is hermitian (`Q̄_{12}(u,v) = Q_{21}(v,u) = u`).
Catalogue: qt-def-hermitian-matrix-q-and-flatness-of-the-family-h-n-q. -/
theorem isHermitian_quv : IsHermitian quv := by
  refine ⟨fun i => by fin_cases i <;> simp [quv], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bar, quv, rename_X]

/-- `Q_{12} = Q_{21} = u` is not hermitian.
Catalogue: qt-def-hermitian-matrix-q-and-flatness-of-the-family-h-n-q. -/
theorem not_isHermitian_quu : ¬ IsHermitian quu := fun h => by
  have := congrFun (congrFun h.2 0) 1
  simp [bar, quu, rename_X, MvPolynomial.X_inj] at this

/-- The constant matrix `1` satisfies `Q̄ = Q` but is not hermitian (`Q_{ii} ≠ 0`).
Catalogue: qt-def-hermitian-matrix-q-and-flatness-of-the-family-h-n-q. -/
theorem not_isHermitian_one :
    ¬ IsHermitian (fun _ _ => 1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ)) :=
  fun h => one_ne_zero (h.1 0)

/-- The one-colour sequence on two strands. -/
def ν₀ : Fin 2 → Unit := fun _ => ()

/-- The duality respects `τ_{i,ν} = 1_{s_i ν} τ_{i,ν} 1_ν` in `H_n(Q)^{opp}`.
Catalogue: qt-con-duality-of-the-quiver-hecke-algebra-with-its-opposite-algebr. -/
theorem toOpposite_cross_rel (Q : Matrix I I (MvPolynomial (Fin 2) k)) (i : Fin (n - 1))
    (ν : Fin n → I) : toOpposite Q n (ι k (.cross i ν)) =
      toOpposite Q n (ι k (.idem (ν ∘ sw i)) * ι k (.cross i ν) * ι k (.idem ν)) := by
  simp only [map_mul, toOpposite, FreeAlgebra.lift_ι_apply]
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
  have h := cross_eq Q i (ν ∘ sw i)
  rw [comp_sw_sw] at h
  rw [← mul_assoc]
  exact h

/-- The duality respects `x_{a,ν} = 1_ν x_{a,ν} 1_ν` in `H_n(Q)^{opp}`.
Catalogue: qt-con-duality-of-the-quiver-hecke-algebra-with-its-opposite-algebr. -/
theorem toOpposite_dot_rel (Q : Matrix I I (MvPolynomial (Fin 2) k)) (a : Fin n)
    (ν : Fin n → I) : toOpposite Q n (ι k (.dot a ν)) =
      toOpposite Q n (ι k (.idem ν) * ι k (.dot a ν) * ι k (.idem ν)) := by
  simp only [map_mul, toOpposite, FreeAlgebra.lift_ι_apply]
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
  rw [← mul_assoc]
  exact dot_eq Q a ν

/-- The duality respects the mixed relation `τ x_1 - x_2 τ = -1_ν` (one colour, two strands): in
`H_2(Q)^{opp}` it reads `x_1 τ - τ x_2 = -1_ν`, i.e. `τ x_2 - x_1 τ = 1_ν`.
Catalogue: qt-con-duality-of-the-quiver-hecke-algebra-with-its-opposite-algebr. -/
theorem toOpposite_mixed (Q : Matrix Unit Unit (MvPolynomial (Fin 2) k)) :
    toOpposite Q 2 (ι k (.cross 0 ν₀) * ι k (.dot 0 ν₀) - ι k (.dot 1 ν₀) * ι k (.cross 0 ν₀)) =
      toOpposite Q 2 (-ι k (.idem ν₀)) := by
  have hs : ν₀ ∘ ⇑(sw (0 : Fin (2 - 1))) = ν₀ := rfl
  have h := rel (Rel.mixed (Q := Q) (0 : Fin (2 - 1)) 1 ν₀)
  have h1 : sw (0 : Fin (2 - 1)) 1 = 0 := rfl
  rw [if_pos rfl, if_neg (by decide), if_pos (by decide), h1, hs] at h
  simp only [map_sub, map_mul, mk_ι] at h
  simp only [map_sub, map_mul, map_neg, toOpposite, FreeAlgebra.lift_ι_apply, hs]
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.unop_op]
  rw [← h, neg_sub]

/-- The reversal respects `x_{a,ν} = 1_ν x_{a,ν} 1_ν`: index and colours are reversed together.
Catalogue: qt-con-reversal-involution-of-the-quiver-hecke-algebra. -/
theorem reversal_dot_rel (Q : Matrix I I (MvPolynomial (Fin 2) k)) (hQ : IsHermitian Q)
    (a : Fin n) (ν : Fin n → I) : reversal Q hQ n (ι k (.dot a ν)) =
      reversal Q hQ n (ι k (.idem ν) * ι k (.dot a ν) * ι k (.idem ν)) := by
  simp only [map_mul, reversal, FreeAlgebra.lift_ι_apply]
  exact dot_eq Q a.rev (ν ∘ Fin.rev)

/-- The reversal sends `τ_{i,ν}` to `-τ_{n-i,ν̄}` (the sign is the source's).
Catalogue: qt-con-reversal-involution-of-the-quiver-hecke-algebra. -/
theorem reversal_cross (Q : Matrix I I (MvPolynomial (Fin 2) k)) (hQ : IsHermitian Q)
    (i : Fin (n - 1)) (ν : Fin n → I) :
    reversal Q hQ n (ι k (.cross i ν)) = -Hull.gen Q n ∅ (.cross i.rev (ν ∘ Fin.rev)) := by
  simp only [reversal, FreeAlgebra.lift_ι_apply] <;> rfl

/-- `a b - c a = e` gives `(-a) b - c (-a) = -e`. -/
theorem neg_mul_sub_mul_neg {A : Type*} [Ring A] (a b c e : A) (h : a * b - c * a = e) :
    -a * b - c * -a = -e := by
  rw [← h, neg_mul, mul_neg, sub_neg_eq_add, neg_sub, neg_add_eq_sub]

/-- The reversal respects the mixed relation `τ x_1 - x_2 τ = -1_ν` (one colour, two strands): it
goes to `-(τ x_2 - x_1 τ) = -1_ν`, so the sign of `τ` is forced.
Catalogue: qt-con-reversal-involution-of-the-quiver-hecke-algebra. -/
theorem reversal_mixed (Q : Matrix Unit Unit (MvPolynomial (Fin 2) k)) (hQ : IsHermitian Q) :
    reversal Q hQ 2 (ι k (.cross 0 ν₀) * ι k (.dot 0 ν₀) - ι k (.dot 1 ν₀) * ι k (.cross 0 ν₀)) =
      reversal Q hQ 2 (-ι k (.idem ν₀)) := by
  have hν : ν₀ ∘ Fin.rev = ν₀ := rfl
  have hs : ν₀ ∘ ⇑(sw (0 : Fin (2 - 1))) = ν₀ := rfl
  have h := rel (Rel.mixed (Q := Q) (0 : Fin (2 - 1)) 1 ν₀)
  have h1 : sw (0 : Fin (2 - 1)) 1 = 0 := rfl
  rw [if_pos rfl, if_neg (by decide), if_pos (by decide), h1, hs] at h
  simp only [map_sub, map_mul] at h
  simp only [map_sub, map_mul, map_neg, reversal, FreeAlgebra.lift_ι_apply, hν]
  rw [show (0 : Fin (2 - 1)).rev = 0 from rfl, show (0 : Fin 2).rev = 1 from rfl,
    show (1 : Fin 2).rev = 0 from rfl]
  exact neg_mul_sub_mul_neg _ _ _ _ h

/-- The zero matrix is hermitian. -/
theorem isHermitian_zero : IsHermitian (0 : Matrix Unit Unit (MvPolynomial (Fin 2) ℤ)) :=
  ⟨fun _ => rfl, by ext; simp [bar]⟩

/-- The Cartan matrix of `A_1 × A_1`. -/
def cartanA1A1 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i = j then 2 else 0

/-- `m_{01} + 2 = 2` for `A_1 × A_1`. -/
theorem cartanA1A1_n : 2 = (-cartanA1A1 0 1).toNat + 2 := by decide

/-- `Perm.reducedWord 0 _ = []`. -/
theorem reducedWord_zero : Equiv.Perm.reducedWord 0 (Equiv.Perm.longestElement 0) = [] := by
  cases h : Equiv.Perm.reducedWord 0 (Equiv.Perm.longestElement 0) with
  | nil => rfl
  | cons a _ => exact a.elim0

/-- `m_{st} = 0`, `i = 1`, in `H_2(C)` (`Q = univQ C`): `e_2 = 1_{(s,t)}` (`b_1 = 1`, `b_0 = 1`).
Catalogue: qt-con-idempotents-e-i-1-from-the-rank-two-subalgebra-of-a-cartan-m. -/
theorem rankTwoIdempotent_A1A1_one :
    rankTwoIdempotent (univQ cartanA1A1) cartanA1A1 (s := 0) (t := 1) (by decide) cartanA1A1_n 1 =
      Hull.gen _ 2 ∅ (.idem ![0, 1]) := by
  have hμ : (fun a : Fin 2 => if a = 1 then (1 : Fin 2) else 0) = ![0, 1] := by
    funext a; fin_cases a <;> rfl
  simp only [rankTwoIdempotent, _root_.NilAffineHecke.bElement, reducedWord_zero, List.map_nil,
    List.prod_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_one, Nat.sub_self,
    zero_mul, Nat.zero_div, pow_zero, List.prod_cons, mul_one, one_mul, map_one, hμ]

/-- `m_{st} = 0`, `i = 0`, any `Q`: `e_1 = 1_{(t,s)}` (`b_0 = 1`, `b_1 = 1`).
Catalogue: qt-con-idempotents-e-i-1-from-the-rank-two-subalgebra-of-a-cartan-m. -/
theorem rankTwoIdempotent_A1A1_zero (Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) :
    rankTwoIdempotent Q cartanA1A1 (s := 0) (t := 1) (by decide) cartanA1A1_n 0 =
      Hull.gen Q 2 ∅ (.idem ![1, 0]) := by
  have hμ : (fun a : Fin 2 => if a = 0 then (1 : Fin 2) else 0) = ![1, 0] := by
    funext a; fin_cases a <;> rfl
  simp only [rankTwoIdempotent, _root_.NilAffineHecke.bElement, reducedWord_zero, List.map_nil,
    List.prod_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.reduceSub, Nat.sub_self,
    zero_mul, Nat.zero_div, pow_zero, List.prod_cons, mul_one, one_mul, map_one, hμ]

/-- The Cartan matrix of `A_2`. -/
def cartanA2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i = j then 2 else -1

/-- `m_{01} + 2 = 3` for `A_2`. -/
theorem cartanA2_n : 3 = (-cartanA2 0 1).toNat + 2 := by decide

/-- A word no longer than any other with the same product is reduced. -/
theorem isReducedWord_of_forall_le (m : ℕ) (l : List (Fin m))
    (h : ∀ l' : List (Fin m), (l'.map (Equiv.Perm.coxeterGen m)).prod =
      (l.map (Equiv.Perm.coxeterGen m)).prod → l.length ≤ l'.length) :
    Equiv.Perm.IsReducedWord m l := by
  show sInf {len | ∃ l' : List (Fin m), l'.length = len ∧
    (l'.map (Equiv.Perm.coxeterGen m)).prod = (l.map (Equiv.Perm.coxeterGen m)).prod} = l.length
  have hl : l.length ∈ {len | ∃ l' : List (Fin m), l'.length = len ∧
      (l'.map (Equiv.Perm.coxeterGen m)).prod = (l.map (Equiv.Perm.coxeterGen m)).prod} :=
    ⟨l, rfl, rfl⟩
  obtain ⟨l', hl', hp⟩ := Nat.sInf_mem ⟨_, hl⟩
  refine le_antisymm (Nat.sInf_le hl) ?_
  rw [← hl']
  exact h l' hp

/-- `[0]` is a reduced word of `s_0 ∈ S_2`. -/
theorem isReducedWord_single_zero : Equiv.Perm.IsReducedWord 1 [0] := by
  refine isReducedWord_of_forall_le 1 [0] fun l' hl' => ?_
  rcases l' with _ | ⟨a, l'⟩
  · exact absurd hl'.symm (by decide)
  · simp only [List.length_cons, List.length_nil, zero_add, le_add_iff_nonneg_left, zero_le]

/-- `w_0 = s_0` in `S_2`. -/
theorem longestElement_one : Equiv.Perm.longestElement 1 = Equiv.Perm.coxeterGen 1 0 := by
  have hmax : Equiv.Perm.coxeterLength 1 (Equiv.Perm.coxeterGen 1 0) ≤
      Equiv.Perm.coxeterLength 1 (Equiv.Perm.longestElement 1) :=
    Classical.choose_spec (Finite.exists_max (Equiv.Perm.coxeterLength 1)) _
  have h1 : Equiv.Perm.coxeterLength 1 (Equiv.Perm.coxeterGen 1 0) = 1 :=
    isReducedWord_single_zero
  have h0 : Equiv.Perm.coxeterLength 1 1 = 0 :=
    isReducedWord_of_forall_le 1 [] fun _ _ => Nat.zero_le _
  have key : ∀ w : Equiv.Perm (Fin 2), w = 1 ∨ w = Equiv.Perm.coxeterGen 1 0 := by decide
  rcases key (Equiv.Perm.longestElement 1) with h | h
  · rw [h, h0, h1] at hmax
    exact absurd hmax (by decide)
  · exact h

/-- `Perm.reducedWord 1 w_0 = [0]`. -/
theorem reducedWord_longestElement_one :
    Equiv.Perm.reducedWord 1 (Equiv.Perm.longestElement 1) = [0] := by
  have hspec := Equiv.Perm.reducedWord_spec 1 (Equiv.Perm.longestElement 1)
  have hlen : (Equiv.Perm.reducedWord 1 (Equiv.Perm.longestElement 1)).length = 1 := by
    have h : Equiv.Perm.coxeterLength 1 ((Equiv.Perm.reducedWord 1
        (Equiv.Perm.longestElement 1)).map (Equiv.Perm.coxeterGen 1)).prod =
        (Equiv.Perm.reducedWord 1 (Equiv.Perm.longestElement 1)).length := hspec.1
    have h2 : ((Equiv.Perm.reducedWord 1 (Equiv.Perm.longestElement 1)).map
        (Equiv.Perm.coxeterGen 1)).prod = Equiv.Perm.longestElement 1 := hspec.2
    have h1 : Equiv.Perm.coxeterLength 1 (Equiv.Perm.longestElement 1) = 1 := by
      rw [longestElement_one]
      exact isReducedWord_single_zero
    rw [h2, h1] at h
    exact h.symm
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  rw [ha, Subsingleton.elim a 0]

/-- `m_{st} = 1` (`A_2`, `n = 3`), `i = 0`, any `Q`, `μ = (t, s, s)`: the second block (offset `1`)
carries `-b_2 = -T_0 X_0`, so `e_1 = -τ_{1,μ} x_{1,μ} 1_μ` (strands `1, 2`; `x_{2,μ}` has exponent
`0`). Catalogue: qt-con-idempotents-e-i-1-from-the-rank-two-subalgebra-of-a-cartan-m. -/
theorem rankTwoIdempotent_A2_zero (Q : Matrix I I (MvPolynomial (Fin 2) k)) (C : Matrix I I ℤ)
    {s t : I} (hst : s ≠ t) (hn : 3 = (-C s t).toNat + 2) :
    rankTwoIdempotent Q C hst hn 0 =
      -(Hull.gen Q 3 ∅ (.cross 1 ![t, s, s]) * Hull.gen Q 3 ∅ (.dot 1 ![t, s, s]) *
        Hull.gen Q 3 ∅ (.idem ![t, s, s])) := by
  have hμ : (fun a : Fin 3 => if a = 0 then t else s) = ![t, s, s] := by
    funext a; fin_cases a <;> rfl
  simp only [rankTwoIdempotent, _root_.NilAffineHecke.bElement, reducedWord_longestElement_one,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dite_true, pow_zero,
    pow_one, mul_one, one_mul, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, hμ,
    Nat.reduceDiv]
  exact (congrArg (· * Hull.gen Q 3 ∅ (.idem ![t, s, s])) (neg_one_mul _)).trans (neg_mul _ _)

/-- `Q` of the `A_2` quiver `0 → 1` on `I = Bool` (`Quiver.klrQ` with `d_{01} = 1`,
`d_{10} = 0`): `Q_{01} = -(u - v) = v - u`, `Q_{10} = u - v`, `Q_{ii} = 0`. -/
def qA2 : Matrix Bool Bool (MvPolynomial (Fin 2) ℤ) := fun i j =>
  match i, j with
  | false, true => X 1 - X 0
  | true, false => X 0 - X 1
  | _, _ => 0

/-- `Q_{A_2}` is hermitian (so `H_n(Q_{A_2})` has the PBW property by Theorem 3.7).
Catalogue: qt-def-hermitian-matrix-q-and-flatness-of-the-family-h-n-q. -/
theorem isHermitian_qA2 : IsHermitian qA2 := by
  refine ⟨fun i => by cases i <;> rfl, ?_⟩
  ext i j
  cases i <;> cases j <;> simp [bar, qA2, rename_X]

/-- `Q_{A_2}` has no constant terms. -/
theorem coeff_zero_qA2 (i j : Bool) : coeff 0 (qA2 i j) = 0 := by
  cases i <;> cases j <;> simp [qA2]

/-- The colour sequence `(0, 1)` on two strands. -/
abbrev ν01 : Fin 2 → Bool := ![false, true]

/-- The colour sequence `(1, 0) = s_1(0, 1)`. -/
abbrev ν10 : Fin 2 → Bool := ![true, false]

/-- `s_1(0, 1) = (1, 0)`. -/
theorem ν01_comp_sw : ν01 ∘ ⇑(sw (0 : Fin (2 - 1))) = ν10 := by
  funext a; fin_cases a <;> decide

/-- The only crossing of two strands separates the two colours of `(0, 1)`. -/
theorem ν01_lft_ne : ∀ i : Fin (2 - 1), ν01 (lft i) ≠ ν01 (rgt i) := by decide

/-- The object `(0, 1) ∈ I^2` of the category `H_2(Q_{A_2})`, `I = Bool`: the source's category
`H_n(Q)` (Remark 3.6) for the `A_2` quiver with two strands of distinct colours.
Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
def catA2 : Cat qA2 2 := ⟨ν01⟩

/-- The object `(1, 0) = s_1(0, 1)` of `H_2(Q_{A_2})`.
Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
def catA2' : Cat qA2 2 := ⟨ν10⟩

/-- `(0, 1) ≠ (1, 0)`: the category has two distinct objects.
Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
theorem catA2_ne : catA2 ≠ catA2' := fun h => by
  have := congrArg (fun c : Cat qA2 2 => c.seq 0) h
  exact absurd this (by decide)

/-- `τ_{1,(0,1)} : (0, 1) → (1, 0)` as a morphism of `H_2(Q_{A_2})`.
Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
def crossA2 : catA2 ⟶ catA2' :=
  (⟨Hull.gen qA2 2 ∅ (.cross 0 ν01), Hull.gen qA2 2 ∅ (.cross 0 ν01), by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      ← mul_assoc]
    have h := cross_eq qA2 0 ν01
    rw [ν01_comp_sw] at h
    exact h.symm⟩ : truncation qA2 2 ν10 ν01)

/-- The morphism `τ_{1,(0,1)}` has underlying element `τ_{1,(0,1)}`.
Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
theorem homVal_crossA2 : homVal crossA2 = Hull.gen qA2 2 ∅ (.cross 0 ν01) := rfl

/-- Generator values of the character `1_{(0,1)} ↦ 1`, every other generator `↦ 0`. -/
def charGen : Gen Bool 2 → ℤ
  | .idem ν => if ν = ν01 then 1 else 0
  | .dot _ _ => 0
  | .cross _ _ => 0

/-- `f(y) e = 0` when every `y_j = 0` and `f` has no constant term. -/
theorem evalMul_eq_zero {A : Type*} [Ring A] [Algebra ℤ A] {m : ℕ}
    (f : MvPolynomial (Fin m) ℤ) (hf : coeff 0 f = 0) (y : Fin m → A) (hy : ∀ j, y j = 0)
    (e : A) : evalMul f y e = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s = 0
  · subst hs
    rw [hf, Algebra.smul_def, map_zero, zero_mul]
  · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hs
    have hj' : s j ≠ 0 := by simpa using hj
    rw [List.prod_eq_zero (List.mem_ofFn.mpr ⟨j, by rw [hy j, zero_pow hj']⟩), zero_mul,
      Algebra.smul_def, mul_zero]

/-- An algebra map commutes with `evalMul`. -/
theorem map_evalMul {A B : Type*} [Ring A] [Algebra ℤ A] [Ring B] [Algebra ℤ B]
    (φ : A →ₐ[ℤ] B) {m : ℕ} (f : MvPolynomial (Fin m) ℤ) (y : Fin m → A) (e : A) :
    φ (evalMul f y e) = evalMul f (fun j => φ (y j)) (φ e) := by
  simp only [evalMul, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_list_prod,
    List.map_ofFn, Function.comp_def, map_pow]

/-- The generator values respect the relations of `H_2(Q_{A_2})`. -/
theorem charGen_rel : ∀ ⦃a b : FreeAlgebra ℤ (Gen Bool 2)⦄, Rel qA2 a b →
    FreeAlgebra.lift ℤ charGen a = FreeAlgebra.lift ℤ charGen b := by
  intro a b h
  cases h with
  | idem ν ν' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, charGen]
    split_ifs <;> simp_all [charGen]
  | dot a ν => simp [charGen]
  | cross i ν => simp [charGen]
  | dot_comm a b ν => simp [charGen]
  | quad i ν =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, charGen, mul_zero]
    rw [map_evalMul]
    exact (evalMul_eq_zero _ (coeff_zero_qA2 _ _) _ (fun j => by fin_cases j <;> simp [charGen])
      _).symm
  | far i j ν h => simp [charGen]
  | braid i j ν h => exact absurd h (by have := j.isLt; omega)
  | mixed i a ν =>
    by_cases hν : ν = ν01
    · subst hν
      rw [if_neg (ν01_lft_ne i)]
      simp [charGen]
    · split_ifs <;> simp [charGen, hν]

/-- The character `χ` of `Hull Q_{A_2} 2`: `1_{(0,1)} ↦ 1`, other generators `↦ 0`. -/
def char : Hull qA2 2 ∅ →ₐ[ℤ] ℤ :=
  RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ charGen, fun a b h => by
    rcases h with h | ⟨h, -⟩
    · exact charGen_rel h
    · simp at h⟩

/-- `χ(1_{(0,1)}) = 1`. -/
theorem char_idem : char (Hull.gen qA2 2 ∅ (.idem ν01)) = 1 := by
  simp [char, Hull.gen, charGen]

/-- `1_{(0,1)} ≠ 0` in `Hull Q_{A_2} 2`: the identity of the object `(0, 1)` is nonzero, so
`H_2(Q_{A_2})` is not the zero category (every `Hom(ν, ν') = 1_{ν'} H 1_ν` zero).
Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
theorem homVal_id_catA2_ne_zero : homVal (𝟙 catA2) ≠ 0 := fun h => by
  have h1 : homVal (𝟙 catA2) = Hull.gen qA2 2 ∅ (.idem ν01) := rfl
  rw [h1] at h
  have h2 := congrArg char h
  rw [map_zero, char_idem] at h2
  exact one_ne_zero h2

/-- `S_2 = {1, s_1}`. -/
theorem perm_two : ∀ w : Equiv.Perm (Fin 2), w = 1 ∨ w = sw 0 := by decide

/-- The choice `J = {(), (1)}` of minimal length words for `S_2 = {1, s_1}`: the source's set `J`
at `n = 2` (p. 23, prose).
Catalogue: qt-con-the-pbw-type-spanning-set-s-of-h-n-q. -/
def minimalWordsTwo : MinimalWords 2 where
  word w := if w = 1 then [] else [0]
  prod_eq w := by
    rcases perm_two w with rfl | rfl
    · simp
    · rw [if_neg (by decide)]
      simp
  minimal w l hl := by
    rcases perm_two w with rfl | rfl
    · simp
    · rw [if_neg (by decide)]
      cases l with
      | nil => exact absurd (congrArg (· 0) hl) (by decide)
      | cons a t => simp

/-- `J(s_1) = (1)`: `J` contains a non-identity word, of length `1 = ℓ(s_1)`.
Catalogue: qt-con-the-pbw-type-spanning-set-s-of-h-n-q. -/
theorem minimalWordsTwo_word_sw : minimalWordsTwo.word (sw 0) = [0] := by
  show (if sw (0 : Fin (2 - 1)) = 1 then [] else [0]) = [0]
  rw [if_neg (by decide)]

/-- `J(1) = ()`. Catalogue: qt-con-the-pbw-type-spanning-set-s-of-h-n-q. -/
theorem minimalWordsTwo_word_one : minimalWordsTwo.word 1 = [] := by
  show (if (1 : Equiv.Perm (Fin 2)) = 1 then [] else [0]) = []
  rw [if_pos rfl]

/-- `τ_{1,(0,0)}` is an endomorphism of the object `(0, 0) ∈ I^2` of `H_2(Q_{A_2})`: the objects
are all of `L = I^n`, sequences with a repeated colour included. A category whose objects are only
the multiplicity-free sequences has no object `(0, 0)` and loses the nil Hecke part `End((0, 0))`.
Catalogue: qt-con-quiver-hecke-algebra-as-a-category. -/
theorem cross_endo_repeated :
    ∃ f : (⟨fun _ => false⟩ : Cat qA2 2) ⟶ ⟨fun _ => false⟩,
      homVal f = Hull.gen qA2 2 ∅ (.cross 0 fun _ => false) :=
  cross_hom qA2 0 _

/-- An algebra map commutes with `evalMul` (any base ring `k`). -/
theorem algHom_evalMul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : A →ₐ[k] B) {m : ℕ} (f : MvPolynomial (Fin m) k) (y : Fin m → A) (e : A) :
    φ (evalMul f y e) = evalMul f (fun j => φ (y j)) (φ e) := by
  simp only [evalMul, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_list_prod,
    List.map_ofFn, Function.comp_def, map_pow]

/-- An algebra map commutes with `braidRHS`. -/
theorem algHom_braidRHS {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : A →ₐ[k] B) (f : MvPolynomial (Fin 2) k) (x₀ x₁ x₂ e : A) :
    φ (braidRHS f x₀ x₁ x₂ e) = braidRHS f (φ x₀) (φ x₁) (φ x₂) (φ e) := by
  simp only [braidRHS, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_pow]

open scoped Classical in
/-- `H_n(Q)` agrees with Rouquier's presentation (§3.2.1): it is the (non-unital) `k`-algebra
generated by the `1_ν, x_{a,ν}, τ_{i,ν}` (`Gen I n`), and in it hold
`1_ν 1_{ν'} = δ_{ν,ν'} 1_ν`, `τ_{i,ν} = 1_{s_i(ν)} τ_{i,ν} 1_ν`, `x_{a,ν} = 1_ν x_{a,ν} 1_ν`,
`x_{a,ν} x_{b,ν} = x_{b,ν} x_{a,ν}`, `τ_{i,s_i(ν)} τ_{i,ν} = Q_{ν_i,ν_{i+1}}(x_{i,ν}, x_{i+1,ν})`,
`τ_{i,s_j(ν)} τ_{j,ν} = τ_{j,s_i(ν)} τ_{i,ν}` for `|i - j| > 1`, the deformed braid relation
(right side `0` unless `ν_i = ν_{i+2}`) and the mixed relation
`τ_{i,ν} x_{a,ν} - x_{s_i(a),s_i(ν)} τ_{i,ν} = -1_ν, 1_ν, 0` (`a = i`, `a = i + 1` with
`ν_i = ν_{i+1}`; otherwise). Catalogue: qt-def-khovanov-lauda-rouquier-algebra. -/
theorem quiverHecke_agreement (Q : Matrix I I (MvPolynomial (Fin 2) k)) (n : ℕ) :
    algebra Q n = NonUnitalAlgebra.adjoin k (Set.range (Hull.gen Q n ∅ : Gen I n → Hull Q n ∅)) ∧
    (∀ ν ν' : Fin n → I, Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.idem ν') =
      if ν = ν' then Hull.gen Q n ∅ (.idem ν) else 0) ∧
    (∀ (i : Fin (n - 1)) (ν : Fin n → I), Hull.gen Q n ∅ (.cross i ν) =
      Hull.gen Q n ∅ (.idem (ν ∘ sw i)) * Hull.gen Q n ∅ (.cross i ν) *
        Hull.gen Q n ∅ (.idem ν)) ∧
    (∀ (a : Fin n) (ν : Fin n → I), Hull.gen Q n ∅ (.dot a ν) =
      Hull.gen Q n ∅ (.idem ν) * Hull.gen Q n ∅ (.dot a ν) * Hull.gen Q n ∅ (.idem ν)) ∧
    (∀ (a b : Fin n) (ν : Fin n → I), Hull.gen Q n ∅ (.dot a ν) * Hull.gen Q n ∅ (.dot b ν) =
      Hull.gen Q n ∅ (.dot b ν) * Hull.gen Q n ∅ (.dot a ν)) ∧
    (∀ (i : Fin (n - 1)) (ν : Fin n → I),
      Hull.gen Q n ∅ (.cross i (ν ∘ sw i)) * Hull.gen Q n ∅ (.cross i ν) =
        evalMul (Q (ν (lft i)) (ν (rgt i)))
          ![Hull.gen Q n ∅ (.dot (lft i) ν), Hull.gen Q n ∅ (.dot (rgt i) ν)]
          (Hull.gen Q n ∅ (.idem ν))) ∧
    (∀ (i j : Fin (n - 1)) (ν : Fin n → I), (i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) →
      Hull.gen Q n ∅ (.cross i (ν ∘ sw j)) * Hull.gen Q n ∅ (.cross j ν) =
        Hull.gen Q n ∅ (.cross j (ν ∘ sw i)) * Hull.gen Q n ∅ (.cross i ν)) ∧
    (∀ (i j : Fin (n - 1)) (ν : Fin n → I), j.1 = i.1 + 1 →
      Hull.gen Q n ∅ (.cross j (ν ∘ sw j ∘ sw i)) * Hull.gen Q n ∅ (.cross i (ν ∘ sw j)) *
          Hull.gen Q n ∅ (.cross j ν) -
        Hull.gen Q n ∅ (.cross i (ν ∘ sw i ∘ sw j)) * Hull.gen Q n ∅ (.cross j (ν ∘ sw i)) *
          Hull.gen Q n ∅ (.cross i ν) =
      if ν (lft i) = ν (rgt j) then
        braidRHS (Q (ν (lft i)) (ν (rgt i))) (Hull.gen Q n ∅ (.dot (lft i) ν))
          (Hull.gen Q n ∅ (.dot (rgt i) ν)) (Hull.gen Q n ∅ (.dot (rgt j) ν))
          (Hull.gen Q n ∅ (.idem ν))
      else 0) ∧
    ∀ (i : Fin (n - 1)) (a : Fin n) (ν : Fin n → I),
      Hull.gen Q n ∅ (.cross i ν) * Hull.gen Q n ∅ (.dot a ν) -
          Hull.gen Q n ∅ (.dot (sw i a) (ν ∘ sw i)) * Hull.gen Q n ∅ (.cross i ν) =
        if ν (lft i) = ν (rgt i) then
          (if a = lft i then -Hull.gen Q n ∅ (.idem ν)
          else if a = rgt i then Hull.gen Q n ∅ (.idem ν) else 0)
        else 0 := by
  refine ⟨rfl, fun ν ν' => ?_, fun i ν => cross_eq Q i ν, fun a ν => dot_eq Q a ν,
    fun a b ν => ?_, fun i ν => ?_, fun i j ν hij => ?_, fun i j ν hij => ?_, fun i a ν => ?_⟩
  · have h := rel (Rel.idem (Q := Q) ν ν')
    simp only [map_mul, apply_ite (mk Q n), map_zero] at h
    exact h
  · have h := rel (Rel.dot_comm (Q := Q) a b ν)
    simp only [map_mul] at h
    exact h
  · have h := rel (Rel.quad (Q := Q) i ν)
    rw [map_mul, algHom_evalMul] at h
    refine h.trans (congrArg₂ (evalMul _) (funext fun j => ?_) rfl)
    fin_cases j <;> rfl
  · have h := rel (Rel.far (Q := Q) i j ν hij)
    simp only [map_mul] at h
    exact h
  · have h := rel (Rel.braid (Q := Q) i j ν hij)
    simp only [map_sub, map_mul, apply_ite (mk Q n), map_zero, algHom_braidRHS] at h
    exact h
  · have h := rel (Rel.mixed (Q := Q) i a ν)
    simp only [map_sub, map_mul, apply_ite (mk Q n), map_neg, map_zero] at h
    exact h

end QuiverHecke.StructureSanity

namespace ComplementaryLemmas.RankTwoIdempotent

open QuiverHecke.StructureSanity

variable {k : Type*} [CommRing k] {I : Type*} {n : ℕ}

/-- The elements `e_1, …, e_n` are idempotents, for every matrix `Q` with `Q_ss = 0`. -/
theorem isIdempotentElem_rankTwoIdempotent (Q : Matrix I I (MvPolynomial (Fin 2) k))
    (C : Matrix I I ℤ) {s t : I} (hst : s ≠ t) (hn : n = (-C s t).toNat + 2) (hQ : Q s s = 0)
    (i : Fin n) : IsIdempotentElem (rankTwoIdempotent Q C hst hn i) := by
  classical
  let μ : Fin n → I := fun a => if a = i then t else s
  let e : Hull Q n ∅ := Hull.gen Q n ∅ (.idem μ)
  let blk : ℕ → ℕ → Hull Q n ∅ := fun o m => match m with
    | 0 => 1
    | m + 1 => (-1) ^ (m * (m + 1) / 2) * FreeAlgebra.lift k (blockLetter Q μ o m)
        (_root_.NilAffineHecke.bElement k m)
  have hμ {a : Fin n} (h : a ≠ i) : μ a = s := if_neg h
  -- one block of strands of colour `s`
  have hblk (o m : ℕ) (hom : o + m ≤ n) (hs : ∀ a : Fin n, o ≤ a → (a : ℕ) < o + m → μ a = s) :
      IsIdempotentElem (blk o m * e) ∧ Commute (blk o m) e := by
    rcases m with - | m
    · exact ⟨(one_mul e).symm ▸ isIdempotentElem_idem Q μ, Commute.one_left _⟩
    · exact ⟨isIdempotentElem_colourBlock Q hQ (by omega) fun a h1 h2 => hs a h1 (by omega),
        ((Commute.neg_one_left _).pow_left _).mul_left (commute_lift
          (commute_blockLetter_idem Q fun a h1 h2 => hs a h1 (by omega)) _)⟩
  have h₁ := hblk 0 i (by omega) fun a _ h => hμ fun e => by rw [e] at h; omega
  have h₂ := hblk (i + 1) (n - 1 - i) (by omega) fun a h _ => hμ fun e => by rw [e] at h; omega
  -- the two blocks have the strand `i` between them
  have h₁₂ : Commute (blk 0 i) (blk (i + 1) (n - 1 - i)) := by
    obtain ⟨i, hi⟩ := i
    rcases i with - | i
    · exact Commute.one_left _
    · simp only at *
      rcases h : n - 1 - (i + 1) with - | m
      · exact Commute.one_right _
      · have hxy (x : Fin (i + 1) ⊕ Fin i) (y : Fin (m + 1) ⊕ Fin m) :
            Commute (blockLetter Q μ 0 i x) (blockLetter Q μ (i + 1 + 1) m y) :=
          commute_blockLetter Q (by omega)
            (fun a _ h => hμ fun e => by rw [e] at h; simp only at h; omega)
            (fun a h _ => hμ fun e => by rw [e] at h; simp only at h; omega) x y
        exact ((Commute.neg_one_left _).pow_left _).mul_left
          (((Commute.neg_one_right _).pow_right _).mul_right
            (commute_lift (k := k) (fun x =>
              (commute_lift (k := k) (fun y => (hxy x y).symm) _).symm) _))
  show IsIdempotentElem (blk 0 i * blk (i + 1) (n - 1 - i) * e)
  have h : blk 0 i * blk (i + 1) (n - 1 - i) * e =
      blk 0 i * e * (blk (i + 1) (n - 1 - i) * e) := by
    rw [mul_assoc (blk 0 i) e, ← mul_assoc e, ← h₂.2.eq, mul_assoc (blk (i + 1) (n - 1 - i)) e e,
      (isIdempotentElem_idem Q μ).eq, mul_assoc]
  rw [h]
  exact h₁.1.mul_of_commute ((h₁₂.mul_right h₁.2).mul_left
    (h₂.2.symm.mul_right (Commute.refl e))) h₂.1

/-- `m_{st} = 1` (`A_2`, `n = 3`), `i = 1`, any `Q`: both blocks have one strand, so `e_2` is
`1_{(s, t, s)}`. -/
theorem rankTwoIdempotent_A2_one (Q : Matrix I I (MvPolynomial (Fin 2) k)) (C : Matrix I I ℤ)
    {s t : I} (hst : s ≠ t) (hn : 3 = (-C s t).toNat + 2) :
    rankTwoIdempotent Q C hst hn 1 = Hull.gen Q 3 ∅ (.idem ![s, t, s]) := by
  have hμ : (fun a : Fin 3 => if a = 1 then t else s) = ![s, t, s] := by
    funext a; fin_cases a <;> rfl
  simp only [rankTwoIdempotent, _root_.NilAffineHecke.bElement, reducedWord_zero, List.map_nil,
    List.prod_cons, List.prod_nil, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_one,
    Fin.val_succ, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, pow_zero, mul_one, one_mul, map_one,
    hμ]

/-- `m_{st} = 1` (`A_2`, `n = 3`), `i = 2`, any `Q`, `μ = (s, s, t)`: the first block carries
`-b_2 = -T_0 X_0`, so `e_3 = -τ_{0,μ} x_{0,μ} 1_μ`. -/
theorem rankTwoIdempotent_A2_two (Q : Matrix I I (MvPolynomial (Fin 2) k)) (C : Matrix I I ℤ)
    {s t : I} (hst : s ≠ t) (hn : 3 = (-C s t).toNat + 2) :
    rankTwoIdempotent Q C hst hn 2 =
      -(Hull.gen Q 3 ∅ (.cross 0 ![s, s, t]) * Hull.gen Q 3 ∅ (.dot 0 ![s, s, t]) *
        Hull.gen Q 3 ∅ (.idem ![s, s, t])) := by
  have hμ : (fun a : Fin 3 => if a = 2 then t else s) = ![s, s, t] := by
    funext a; fin_cases a <;> rfl
  simp only [rankTwoIdempotent, _root_.NilAffineHecke.bElement, reducedWord_longestElement_one,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dite_true, pow_zero,
    pow_one, mul_one, one_mul, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, hμ,
    Nat.reduceDiv, Fin.val_two]
  exact (congrArg (· * Hull.gen Q 3 ∅ (.idem ![s, s, t])) (neg_one_mul _)).trans (neg_mul _ _)

/-- A real example: for the quiver `0 → 1`, with `s = 0` and `t = 1`, the algebra `H_3(Q)` acts on
`ℤ³`, where `1_ν` is not zero for `ν = (t, s, s)` and for `ν = (s, t, s)` alone. There `e_1` and `e_2`
are the projections to the second and to the third basis vector, and `e_3` is `0`. -/
theorem exists_algHom_rankTwoIdempotent (C : Matrix Bool Bool ℤ)
    (hn : 3 = (-C false true).toNat + 2) :
    ∃ ρ : Hull qA2 3 ∅ →ₐ[ℤ] Matrix (Fin 3) (Fin 3) ℤ,
      ρ (rankTwoIdempotent qA2 C (by decide) hn 0) = !![0, 0, 0; 0, 1, 0; 0, 0, 0] ∧
      ρ (rankTwoIdempotent qA2 C (by decide) hn 1) = !![0, 0, 0; 0, 0, 0; 0, 0, 1] ∧
      ρ (rankTwoIdempotent qA2 C (by decide) hn 2) = 0 := by
  obtain ⟨ρ, hρ⟩ := ThreeStrands.exists_algHom (Q := qA2) fun i j => by
    cases i <;> cases j <;> simp [qA2] <;> ring
  refine ⟨ρ, ?_⟩
  rw [rankTwoIdempotent_A2_zero, rankTwoIdempotent_A2_one, rankTwoIdempotent_A2_two]
  simp only [map_neg, map_mul, hρ]
  decide +kernel

end ComplementaryLemmas.RankTwoIdempotent
