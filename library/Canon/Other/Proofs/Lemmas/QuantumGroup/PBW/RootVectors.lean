import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.Basis
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator

/-!
# Root vectors in the quantum group of any root datum

The root vectors are the images of those of the root lattice, those in the `F i` are non-zero
multiples of the exchanges of those in the `E i`, and so every monomial in them is a multiple of
the image of a monomial in the half.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {k : Type*} [Field k] {q : kˣ}

variable (R k) in
/-- The map of free algebras on the generators from the root lattice to the lattice of `R`. -/
def freeFromRootLattice : D.rootLattice.QuantumGroupFree k →ₐ[k] R.QuantumGroupFree k :=
  FreeAlgebra.lift k <| Sum.elim (fun j => FreeAlgebra.ι k (Sum.inl j))
    (Sum.elim (fun j => FreeAlgebra.ι k (Sum.inr (Sum.inl j)))
      fun γ => FreeAlgebra.ι k (Sum.inr (Sum.inr (R.rootHom γ))))

lemma freeFromRootLattice_braidSymmetry (i : I) (x : D.rootLattice.QuantumGroupFree k) :
    freeFromRootLattice R k (D.rootLattice.braidLift q i x) =
      R.braidLift q i (freeFromRootLattice R k x) := by
  refine AlgHom.congr_fun
    (φ₁ := (freeFromRootLattice R k).comp (D.rootLattice.braidLift q i))
    (φ₂ := (R.braidLift q i).comp (freeFromRootLattice R k))
    (FreeAlgebra.hom_ext (funext fun g => ?_)) x
  have hroot : R.rootHom (D.rootLattice.root i) = R.root i := by
    simp [show D.rootLattice.root i = single i 1 from rfl]
  rcases g with j | j | γ
  · by_cases h : j = i
    · simp [freeFromRootLattice, RootDatum.braidLift, h, hroot]
    · simp [freeFromRootLattice, RootDatum.braidLift, h, map_sum]
  · by_cases h : j = i
    · simp [freeFromRootLattice, RootDatum.braidLift, h, hroot]
    · simp [freeFromRootLattice, RootDatum.braidLift, h, map_sum]
  · simp [freeFromRootLattice, RootDatum.braidLift, R.reflection_rootHom,
      CartanDatum.simpleReflection]

lemma freeFromRootLattice_braidWord : ∀ (w : List I) (x : D.rootLattice.QuantumGroupFree k),
    freeFromRootLattice R k (D.rootLattice.braidWord q w x) =
      R.braidWord q w (freeFromRootLattice R k x)
  | [], _ => rfl
  | i :: w, x => (freeFromRootLattice_braidSymmetry i _).trans
      (congrArg _ (freeFromRootLattice_braidWord w x))

lemma fromRootLattice_mk (x : D.rootLattice.QuantumGroupFree k) :
    fromRootLattice R q (mk D.rootLattice q x) = mk R q (freeFromRootLattice R k x) := by
  refine AlgHom.congr_fun (φ₁ := (fromRootLattice R q).comp (mk D.rootLattice q))
    (φ₂ := (mk R q).comp (freeFromRootLattice R k)) (FreeAlgebra.hom_ext (funext fun g => ?_)) x
  rcases g with j | j | γ
  · exact (fromRootLattice_E (R := R) (q := q) j).trans (by simp [freeFromRootLattice, E])
  · exact (fromRootLattice_F (R := R) (q := q) j).trans (by simp [freeFromRootLattice, F])
  · exact (fromRootLattice_K (R := R) (q := q) γ).trans (by simp [freeFromRootLattice, K])

lemma rootVectorE_eq (w : List I) (r : Fin w.length) :
    rootVectorE R q w r = fromRootLattice R q (rootVectorE D.rootLattice q w r) := by
  rw [rootVectorE, rootVectorE, fromRootLattice_mk, freeFromRootLattice_braidWord]
  simp [freeFromRootLattice]

lemma rootVectorF_eq (w : List I) (r : Fin w.length) :
    rootVectorF R q w r = fromRootLattice R q (rootVectorF D.rootLattice q w r) := by
  rw [rootVectorF, rootVectorF, fromRootLattice_mk, freeFromRootLattice_braidWord]
  simp [freeFromRootLattice]

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

lemma rootVectorF_cons_zero (i : I) (w : List I) :
    rootVectorF D.rootLattice q (i :: w) 0 = F i := by
  simp [rootVectorF, RootDatum.braidWord, F]

lemma rootVectorF_cons_succ (i : I) (w : List I) (r : Fin w.length) :
    rootVectorF D.rootLattice q (i :: w) r.succ =
      braidEquiv D hq i (rootVectorF D.rootLattice q w r) := by
  simp [rootVectorF, RootDatum.braidWord]

include hq in
/-- A root vector in the `F i` is a non-zero multiple of the exchange of the one in the `E i`. -/
theorem exists_rootVectorF_eq_smul_flipHom (hD : D.IsFiniteType) :
    ∀ {w : List I}, D.IsReducedWord w → ∀ r : Fin w.length, ∃ c : k, c ≠ 0 ∧
      rootVectorF D.rootLattice q w r =
        c • flipHom D.rootLattice q (rootVectorE D.rootLattice q w r) := by
  intro w
  induction w with
  | nil => exact fun _ r => r.elim0
  | cons i w ih =>
    intro hw r
    induction r using Fin.cases with
    | zero =>
      refine ⟨1, one_ne_zero, (rootVectorF_cons_zero i w).trans ?_⟩
      rw [rootVectorE_cons_zero, flipHom_E, one_smul]
    | succ r =>
      obtain ⟨B⟩ := nonempty_wordBasis hq hD hw.of_cons
      obtain ⟨c, hc, e⟩ := ih hw.of_cons r
      obtain ⟨c', hc', e'⟩ := exists_braidEquiv_negHom hq i (D.wordRoot w r)
      refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
      rw [rootVectorF_cons_succ hq, rootVectorE_cons_succ hq, e, map_smul, ← B.posHom_vec,
        flipHom_posHom, e' _ (B.mem_degree r), smul_smul]

variable (R q) in
/-- The image of the half in the `E i`. -/
def posImage : Pos D q →ₐ[k] QuantumGroup R q := (fromRootLattice R q).comp (posHom D q)

variable (R q) in
/-- The image of the half in the `F i`. -/
def negImage : Pos D q →ₐ[k] QuantumGroup R q := (fromRootLattice R q).comp (negHom D q)

@[simp] lemma posImage_theta (i : I) : posImage R q (theta D q i) = E i := by simp [posImage]

@[simp] lemma negImage_theta (i : I) : negImage R q (theta D q i) = F i := by simp [negImage]

lemma posImage_injective : Function.Injective (posImage R q) := by
  have h : posImage R q = ((positivePart R q).val).comp (posToPart R q) :=
    Pos.hom_ext fun i => by simp [posToPart_theta, posGen]
  rw [h]
  exact Subtype.val_injective.comp (posToPart_injective R q)

lemma negImage_injective : Function.Injective (negImage R q) := by
  have h : negImage R q = (flipHom R q).comp (posImage R q) := Pos.hom_ext fun i => by simp
  rw [h]
  exact (Function.Involutive.injective flipHom_flipHom).comp posImage_injective

lemma adjoin_range_theta : Algebra.adjoin k (Set.range (theta D q)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using Pos.induction with
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | theta l => exact Algebra.subset_adjoin ⟨l, rfl⟩
  | mul a b ha hb => exact mul_mem (ha trivial) (hb trivial)
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)

lemma range_posImage : (posImage R q).range = positivePart R q := by
  rw [← Algebra.map_top, ← adjoin_range_theta, AlgHom.map_adjoin, ← Set.range_comp, positivePart]
  congr 1
  simp [Function.comp_def]

lemma range_negImage : (negImage R q).range = negativePart R q := by
  rw [← Algebra.map_top, ← adjoin_range_theta, AlgHom.map_adjoin, ← Set.range_comp, negativePart]
  congr 1
  simp [Function.comp_def]

variable {w : List I} (B : WordBasis D q w)

lemma rootVectorE_eq_posImage (r : Fin w.length) :
    rootVectorE R q w r = posImage R q (B.vec r) := by
  rw [rootVectorE_eq, ← B.posHom_vec]
  rfl

include hq in
lemma exists_rootVectorF_eq_smul_negImage (hD : D.IsFiniteType) (hw : D.IsReducedWord w)
    (r : Fin w.length) :
    ∃ c : k, c ≠ 0 ∧ rootVectorF R q w r = c • negImage R q (B.vec r) := by
  obtain ⟨c, hc, e⟩ := exists_rootVectorF_eq_smul_flipHom hq hD hw r
  refine ⟨c, hc, ?_⟩
  rw [rootVectorF_eq, e, map_smul, ← B.posHom_vec, flipHom_posHom]
  rfl

lemma pbwE_eq (m : Fin w.length → ℕ) :
    pbwE R q w m = posImage R q (increasingMonomial B.vec m) := by
  simp only [map_increasingMonomial, ← rootVectorE_eq_posImage]
  rfl

/-- Scalars come out of a monomial in decreasing order. -/
lemma decreasingMonomial_smul {A : Type*} [Ring A] [Algebra k A] : ∀ {n : ℕ} (c : Fin n → k)
    (v : Fin n → A) (m : Fin n → ℕ), decreasingMonomial (fun r => c r • v r) m =
      (∏ r, c r ^ m r) • decreasingMonomial v m
  | 0, c, v, m => by simp [decreasingMonomial]
  | n + 1, c, v, m => by
    rw [show (fun r => c r • v r) = Fin.cons (c 0 • v 0) fun r => c r.succ • v r.succ from
        funext fun r => r.cases (by simp) fun s => by simp,
      decreasingMonomial_cons, decreasingMonomial_smul, smul_pow, smul_mul_smul_comm,
      ← Fin.cons_self_tail v, decreasingMonomial_cons, Fin.prod_univ_succ, mul_comm]
    rfl

/-- Divided powers are a scalar multiple of powers, in decreasing order. -/
lemma prod_smul_pow_reverse {A : Type*} [Ring A] [Algebra k A] : ∀ {n : ℕ} (c : Fin n → k)
    (v : Fin n → A) (m : Fin n → ℕ), (List.ofFn fun r => c r • v r ^ m r).reverse.prod =
      (∏ r, c r) • decreasingMonomial v m
  | 0, c, v, m => by simp [decreasingMonomial]
  | n + 1, c, v, m => by
    simp only [decreasingMonomial, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, Fin.prod_univ_succ]
    rw [prod_smul_pow_reverse (fun r => c r.succ) (fun r => v r.succ) fun r => m r.succ,
      smul_mul_smul_comm, mul_comm (c 0)]
    rfl

include hq in
lemma exists_pbwF_eq_smul (hD : D.IsFiniteType) (hw : D.IsReducedWord w)
    (m : Fin w.length → ℕ) :
    ∃ c : k, c ≠ 0 ∧ pbwF R q w m = c • negImage R q (decreasingMonomial B.vec m) := by
  choose c hc e using fun r => exists_rootVectorF_eq_smul_negImage (R := R) hq B hD hw r
  refine ⟨∏ r, c r ^ m r, Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hc r), ?_⟩
  rw [map_decreasingMonomial, ← decreasingMonomial_smul, ← funext e]
  rfl

include hq in
lemma exists_pbwDividedE_eq_smul (m : Fin w.length → ℕ) :
    ∃ c : k, c ≠ 0 ∧
      pbwDividedE R q w m = c • posImage R q (decreasingMonomial B.vec m) := by
  refine ⟨∏ r, (qFactorial (q ^ D.d (w.get r)) (m r))⁻¹,
    Finset.prod_ne_zero_iff.2 fun r _ => inv_ne_zero (qFactorial_qi_ne_zero hq _ _), ?_⟩
  rw [pbwDividedE, prod_smul_pow_reverse, map_decreasingMonomial]
  simp only [← rootVectorE_eq_posImage]

include hq in
lemma exists_pbwDividedF_eq_smul (hD : D.IsFiniteType) (hw : D.IsReducedWord w)
    (m : Fin w.length → ℕ) :
    ∃ c : k, c ≠ 0 ∧
      pbwDividedF R q w m = c • negImage R q (decreasingMonomial B.vec m) := by
  obtain ⟨c, hc, e⟩ := exists_pbwF_eq_smul (R := R) hq B hD hw m
  refine ⟨(∏ r, (qFactorial (q ^ D.d (w.get r)) (m r))⁻¹) * c, mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun r _ => inv_ne_zero (qFactorial_qi_ne_zero hq _ _)) hc, ?_⟩
  rw [pbwDividedF, prod_smul_pow_reverse, mul_smul, ← e]
  rfl

end Canon.QuantumGroup

end
