import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BraidDescent
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.WordRoots
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Evaluation
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.PBW

/-!
# Weights of root vectors and of PBW monomials

In finite type, at the scalings `2 d_i`, the root vector `E_{γ_r}` is the image of a generator
under the endomorphisms `T_i` of `U_ℏ`, so `[H_j, E_{γ_r}] = ⟨h_j, γ_r⟩ E_{γ_r}`, and `F_{γ_r}` has
the opposite weight.

## Main statements

* `Canon.FormalQuantumGroup.rootVectorE_cons_succ`, `rootVectorF_cons_succ`.
* `Canon.FormalQuantumGroup.H_mul_rootVector`.
* `Canon.FormalQuantumGroup.H_mul_pbwMonomial_of_descent`.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open Finsupp PowerSeries

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ}

omit [Algebra ℚ k] in
/-- The constant series of a multiple is the multiple of the constant series. -/
private theorem constantSeries_smul {A : Type*} [Ring A] [Algebra k A] (c : k) (x : A) :
    PowerSeries.C (c • x) = c • PowerSeries.C x := by
  ext n
  rcases n with _ | n <;> simp

omit [Fintype I] [DecidableEq I] in
/-- An algebra map that takes each `H_j` to `H_j - a_ji H_i` reflects weights. -/
theorem H_mul_map_sub_map_mul_H {f : FormalQuantumGroup D.a d →ₐ[k] FormalQuantumGroup D.a d}
    {i : I} (hf : ∀ j, f (H D.a d j) = H D.a d j - (D.a j i : k) • H D.a d i)
    {x : FormalQuantumGroup D.a d} {γ : I →₀ ℤ}
    (hx : ∀ j, H D.a d j * x - x * H D.a d j = (D.rootLattice.coroot j γ : k) • x) (j : I) :
    H D.a d j * f x - f x * H D.a d j =
      (D.rootLattice.coroot j (D.simpleReflection i γ) : k) • f x := by
  have key : ∀ l, (H D.a d l * f x - f x * H D.a d l) -
      (D.a l i : k) • (H D.a d i * f x - f x * H D.a d i) =
        (D.rootLattice.coroot l γ : k) • f x := fun l => by
    rw [← map_smul, ← hx l, map_sub, map_mul, map_mul, hf, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_sub]
    abel
  have hi : H D.a d i * f x - f x * H D.a d i = -((D.rootLattice.coroot i γ : k) • f x) := by
    have h := key i
    rw [D.a_self, Int.cast_ofNat, two_smul, sub_add_cancel_left] at h
    rw [← h, neg_neg]
  have h := key j
  rw [hi, smul_neg, sub_neg_eq_add, ← eq_sub_iff_add_eq] at h
  rw [h, smul_smul, ← sub_smul]
  congr 1
  rw [show D.simpleReflection i γ = D.rootLattice.reflection i γ from rfl,
    RootDatum.reflection_apply, map_sub, map_smul, RootDatum.coroot_root, smul_eq_mul]
  push_cast
  ring

omit [Fintype I] [DecidableEq I] in
/-- Weights add along products. -/
theorem H_mul_mul_sub_mul_mul_H {j : I} {x y : FormalQuantumGroup D.a d} {u v : k}
    (hx : H D.a d j * x - x * H D.a d j = u • x) (hy : H D.a d j * y - y * H D.a d j = v • y) :
    H D.a d j * (x * y) - x * y * H D.a d j = (u + v) • (x * y) := by
  rw [← mul_assoc, sub_eq_iff_eq_add.1 hx, add_mul, mul_assoc x, sub_eq_iff_eq_add.1 hy, mul_add,
    smul_mul_assoc, mul_smul_comm, add_smul, mul_assoc x y]
  abel

omit [Fintype I] [DecidableEq I] in
/-- Weights add along lists. -/
theorem H_mul_prod_sub_prod_mul_H {j : I} : ∀ l : List (FormalQuantumGroup D.a d × k),
    (∀ p ∈ l, H D.a d j * p.1 - p.1 * H D.a d j = p.2 • p.1) →
      H D.a d j * (l.map Prod.fst).prod - (l.map Prod.fst).prod * H D.a d j =
        (l.map Prod.snd).sum • (l.map Prod.fst).prod
  | [], _ => by simp
  | p :: l, h => by
    simpa using H_mul_mul_sub_mul_mul_H (h p List.mem_cons_self)
      (H_mul_prod_sub_prod_mul_H l fun q hq => h q (List.mem_cons_of_mem _ hq))

omit [Fintype I] [DecidableEq I] in
/-- A multiple of a power of an element of weight `u` has weight `m u`. -/
theorem H_mul_scalar_mul_pow {j : I} {x : FormalQuantumGroup D.a d} {u : k}
    (hx : H D.a d j * x - x * H D.a d j = u • x) (s : PowerSeries k) (m : ℕ) :
    H D.a d j * (algebraMap _ _ s * x ^ m) - algebraMap _ _ s * x ^ m * H D.a d j =
      ((m : k) * u) • (algebraMap _ _ s * x ^ m) := by
  have hs : H D.a d j * algebraMap (PowerSeries k) _ s - algebraMap _ _ s * H D.a d j =
      (0 : k) • algebraMap (PowerSeries k) (FormalQuantumGroup D.a d) s := by
    rw [zero_smul, Algebra.commutes, sub_self]
  have hp : ∀ n : ℕ, H D.a d j * x ^ n - x ^ n * H D.a d j = ((n : k) * u) • x ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, H_mul_mul_sub_mul_mul_H ih hx, Nat.cast_succ, add_mul, one_mul]
  simpa using H_mul_mul_sub_mul_mul_H hs (hp m)

omit [DecidableEq I] in
/-- A series in the `H i` commutes with each `H j`. -/
theorem commute_H_K (γ : I →₀ ℤ) (j : I) : Commute (H D.a d j) (K D.a d γ) := by
  let φ : Free I k →ₐ[k] FormalQuantumGroup D.a d := (mk D.a d).comp (constSeries k (Free I k))
  set x : Free I k := ∑ i, (algebraMap ℤ k (γ i) * half d i) • freeH i with hx
  have hc : Commute (φ (freeH j)) (φ x) := by
    rw [hx, map_sum]
    exact Commute.sum_right _ _ _ fun i _ => by
      rw [map_smul]
      exact (commute_H D.a d j i).smul_right _
  show mk D.a d _ * mk D.a d _ = mk D.a d _ * mk D.a d _
  rw [← map_mul, ← map_mul, mk_eq_mk_iff]
  refine HAdic.mem_closedSpan_of_coeff fun N => ?_
  rw [map_sub, coeff_C_mul, coeff_mul_C, map_sub, ← sub_zero (_ - _), ← mk_eq_mk_iff, map_sub,
    map_zero, sub_eq_zero]
  change φ (freeH j * coeff N (expSeries (k := k) x)) = φ (coeff N (expSeries (k := k) x) * freeH j)
  simp only [expSeries, coeff_mk, map_mul, map_smul, map_pow]
  exact ((hc.pow_right N).smul_right _).eq


section Descent

variable {i : I} {w : List I} {f : FormalQuantumGroup D.a d →ₐ[k] FormalQuantumGroup D.a d}

omit [Fintype I] in
/-- An endomorphism induced by `T_i` carries the root vectors `E` of a word to the later ones of
the word with `i` in front. -/
theorem rootVectorE_cons_succ
    (hf : ∀ u, f (mk D.a d u) = mk D.a d (HAdic.extend (braidSymmetry D.a d i) u))
    (r : Fin w.length) :
    rootVectorE D.a d (i :: w) r.succ = f (rootVectorE D.a d w r) :=
  (hf _).symm

omit [Fintype I] in
/-- An endomorphism induced by `T_i` carries the root vectors `F` of a word to the later ones of
the word with `i` in front. -/
theorem rootVectorF_cons_succ
    (hf : ∀ u, f (mk D.a d u) = mk D.a d (HAdic.extend (braidSymmetry D.a d i) u))
    (r : Fin w.length) :
    rootVectorF D.a d (i :: w) r.succ = f (rootVectorF D.a d w r) :=
  (hf _).symm

omit [Fintype I] in
/-- An endomorphism induced by `T_i` takes `H_j` to `H_j - a_ji H_i`. -/
theorem map_H_eq_of_braidSymmetry
    (hf : ∀ u, f (mk D.a d u) = mk D.a d (HAdic.extend (braidSymmetry D.a d i) u)) (j : I) :
    f (H D.a d j) = H D.a d j - (D.a j i : k) • H D.a d i := by
  rw [H, hf, HAdic.extend_apply_C, (braidSymmetry_generators D.a d i j).1, map_sub, map_sub, H,
    constantSeries_smul, map_smul]

end Descent

omit [Fintype I] in
/-- If the symmetries `T_i` act on `U_ℏ`, the root vector `E_{γ_r}` has weight `γ_r` and `F_{γ_r}`
has weight `-γ_r`. -/
theorem H_mul_rootVector_of_descent
    (hT : ∀ i, ∃ f : FormalQuantumGroup D.a d →ₐ[k] FormalQuantumGroup D.a d, ∀ u,
      f (mk D.a d u) = mk D.a d (HAdic.extend (braidSymmetry D.a d i) u)) :
    ∀ (w : List I) (r : Fin w.length) (j : I),
      (H D.a d j * rootVectorE D.a d w r - rootVectorE D.a d w r * H D.a d j =
        (D.rootLattice.coroot j (D.wordRoot w r) : k) • rootVectorE D.a d w r) ∧
      (H D.a d j * rootVectorF D.a d w r - rootVectorF D.a d w r * H D.a d j =
        (D.rootLattice.coroot j (-D.wordRoot w r) : k) • rootVectorF D.a d w r)
  | [], r => r.elim0
  | i :: w, ⟨0, h⟩ => fun j => by
    have hE := mk_eq_mk_iff.2 (show _ - 0 ∈ HAdic.closedSpan {z | Rel d D.a z} by
      rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.H_E (d := d) (a := D.a) j i))
    have hF := mk_eq_mk_iff.2 (show _ - 0 ∈ HAdic.closedSpan {z | Rel d D.a z} by
      rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.H_F (d := d) (a := D.a) j i))
    simp only [map_sub, map_add, map_mul, map_zero, sub_eq_zero] at hE hF
    rw [CartanDatum.wordRoot_cons_zero, map_neg, Int.cast_neg, neg_smul]
    simp only [rootVectorE, rootVectorF, List.take_zero, braidWord, List.foldr_nil,
      List.get_eq_getElem, List.getElem_cons_zero, H, constSeries]
    refine ⟨?_, ?_⟩
    · simpa [CartanDatum.rootLattice, constantSeries_smul] using hE
    · rw [eq_neg_iff_add_eq_zero]
      simpa [CartanDatum.rootLattice, constantSeries_smul] using hF
  | i :: w, ⟨n + 1, h⟩ => fun j => by
    obtain ⟨f, hf⟩ := hT i
    have hr : (⟨n + 1, h⟩ : Fin (i :: w).length) =
        (⟨n, Nat.lt_of_succ_lt_succ h⟩ : Fin w.length).succ := rfl
    rw [hr, rootVectorE_cons_succ hf, rootVectorF_cons_succ hf, CartanDatum.wordRoot_cons_succ,
      ← map_neg (D.simpleReflection i)]
    exact ⟨H_mul_map_sub_map_mul_H (map_H_eq_of_braidSymmetry hf)
        (fun l => (H_mul_rootVector_of_descent hT w _ l).1) j,
      H_mul_map_sub_map_mul_H (map_H_eq_of_braidSymmetry hf)
        (fun l => (H_mul_rootVector_of_descent hT w _ l).2) j⟩

/-- If the symmetries `T_i` act on `U_ℏ`, the monomial `F^(m) K_m H^κ E^(n)` has the weight
`∑ n_r γ_r - ∑ m_r γ_r`. -/
theorem H_mul_pbwMonomial_of_descent
    (hT : ∀ i, ∃ f : FormalQuantumGroup D.a d →ₐ[k] FormalQuantumGroup D.a d, ∀ u,
      f (mk D.a d u) = mk D.a d (HAdic.extend (braidSymmetry D.a d i) u))
    (w : List I) (m n : Fin w.length → ℕ) (κ : I → ℕ) (j : I) :
    H D.a d j * pbwMonomial D d w m κ n - pbwMonomial D d w m κ n * H D.a d j =
      (D.rootLattice.coroot j (∑ r, n r • D.wordRoot w r - ∑ r, m r • D.wordRoot w r) : k) •
        pbwMonomial D d w m κ n := by
  have part : ∀ (v : Fin w.length → FormalQuantumGroup D.a d) (e : Fin w.length → I →₀ ℤ)
      (c : Fin w.length → ℕ),
      (∀ r, H D.a d j * v r - v r * H D.a d j = (D.rootLattice.coroot j (e r) : k) • v r) →
      H D.a d j * (List.ofFn fun r => algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
            (invFactorial d (w.get r) (c r)) * v r ^ c r).reverse.prod -
          (List.ofFn fun r => algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
            (invFactorial d (w.get r) (c r)) * v r ^ c r).reverse.prod * H D.a d j =
        (D.rootLattice.coroot j (∑ r, c r • e r) : k) •
          (List.ofFn fun r => algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
            (invFactorial d (w.get r) (c r)) * v r ^ c r).reverse.prod := by
    intro v e c hv
    have h := H_mul_prod_sub_prod_mul_H (j := j)
      ((List.ofFn fun r => (algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
        (invFactorial d (w.get r) (c r)) * v r ^ c r,
          (c r : k) * (D.rootLattice.coroot j (e r) : k))).reverse) fun p hp => by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hp)
      exact H_mul_scalar_mul_pow (hv r) _ _
    simp only [List.map_reverse, List.map_ofFn, Function.comp_def, List.sum_reverse,
      List.sum_ofFn] at h
    rw [h]
    congr 1
    simp [map_sum, map_nsmul]
  have hroot := H_mul_rootVector_of_descent hT w
  have hF := part (rootVectorF D.a d w) (fun r => -D.wordRoot w r) m fun r => (hroot r j).2
  have hE := part (rootVectorE D.a d w) (D.wordRoot w) n fun r => (hroot r j).1
  have hK : H D.a d j * K D.a d (∑ r, m r • D.wordRoot w r) -
      K D.a d (∑ r, m r • D.wordRoot w r) * H D.a d j =
        (0 : k) • K D.a d (∑ r, m r • D.wordRoot w r) := by
    rw [zero_smul, (commute_H_K _ j).eq, sub_self]
  have hH : H D.a d j * cartanMonomial D.a d κ - cartanMonomial D.a d κ * H D.a d j =
      (0 : k) • cartanMonomial D.a d κ := by
    have hc : Commute (H D.a d j) (cartanMonomial D.a d κ) :=
      Finset.noncommProd_commute _ _ _ _ fun l _ =>
        ((commute_H D.a d j l).smul_right _).pow_right _
    rw [zero_smul, hc.eq, sub_self]
  rw [pbwMonomial, H_mul_mul_sub_mul_mul_H
    (H_mul_mul_sub_mul_mul_H (H_mul_mul_sub_mul_mul_H hF hK) hH) hE]
  congr 1
  simp [sub_eq_neg_add]

section FiniteType

variable {k : Type*} [Field k] [Algebra ℚ k]

/-- In finite type the root vectors `E_{γ_r}` and `F_{γ_r}` have the weights `γ_r` and `-γ_r`. -/
theorem H_mul_rootVector (hD : D.IsFiniteType) (w : List I) (r : Fin w.length) (j : I) :
    let d := D.doubledScaling k
    (H D.a d j * rootVectorE D.a d w r - rootVectorE D.a d w r * H D.a d j =
        (D.rootLattice.coroot j (D.wordRoot w r) : k) • rootVectorE D.a d w r) ∧
      (H D.a d j * rootVectorF D.a d w r - rootVectorF D.a d w r * H D.a d j =
        (D.rootLattice.coroot j (-D.wordRoot w r) : k) • rootVectorF D.a d w r) :=
  H_mul_rootVector_of_descent (exists_braidSymmetry_hom hD) w r j

end FiniteType

end Canon.FormalQuantumGroup

end
