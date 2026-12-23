import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination
import Canon.Soergel.Bimodule
import Canon.Soergel.Tensor

/-!
# Rouquier complexes

The Rouquier complex of a braid word is the tensor product over the polynomial ring of two-term
complexes, one for each letter, built from the bimodules `B_i` and `R`. Two normalisations of the
gradings are in use, that of Elias and Hogancamp (`Soergel.rouquierEH`) and that of Hogancamp and
Mellit (`Soergel.rouquierHM`).
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The complex `(A → B)` built from two complexes of graded bimodules and a homomorphism of
bimodules `f` from `A` to `B` of homological degree one with `d ∘ f + f ∘ d = 0`: the direct
sum of `A` and `B` with differential `(x, y) ↦ (d x, f x + d y)`.

See more: hogancamp-mellit-torus-link-homology p.7 -/
def cone (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f)
    (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) : BimoduleComplex k n where
  carrier := A.carrier × B.carrier
  xl i := (A.xl i).prodMap (B.xl i)
  xr i := (A.xr i).prodMap (B.xr i)
  xl_comm i j := by
    ext m <;> simp [A.xl_comm_apply i j, B.xl_comm_apply i j]
  xr_comm i j := by
    ext m <;> simp [A.xr_comm_apply i j, B.xr_comm_apply i j]
  xl_xr_comm i j := by
    ext m <;> simp [A.xl_xr_comm_apply i j, B.xl_xr_comm_apply i j]
  piece a b := (A.piece a b).prod (B.piece a b)
  isInternal := Internal.isInternal_prod (fun p : ℤ × ℤ => A.piece p.1 p.2)
    (fun p : ℤ × ℤ => B.piece p.1 p.2) A.isInternal B.isInternal
  xl_mem i a b m hm := ⟨A.xl_mem i a b m.1 hm.1, B.xl_mem i a b m.2 hm.2⟩
  xr_mem i a b m hm := ⟨A.xr_mem i a b m.1 hm.1, B.xr_mem i a b m.2 hm.2⟩
  d := (A.d ∘ₗ LinearMap.fst k A.carrier B.carrier).prod
    (f ∘ₗ LinearMap.fst k A.carrier B.carrier + B.d ∘ₗ LinearMap.snd k A.carrier B.carrier)
  d_xl i := by
    have h := fun m => LinearMap.congr_fun (hf.1 i) m
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    ext m <;> simp [A.d_xl_apply, B.d_xl_apply, h]
  d_xr i := by
    have h := fun m => LinearMap.congr_fun (hf.2.1 i) m
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    ext m <;> simp [A.d_xr_apply, B.d_xr_apply, h]
  d_mem a b m hm := ⟨A.d_mem a b m.1 hm.1, add_mem (hf.2.2 a b m.1 hm.1) (B.d_mem a b m.2 hm.2)⟩
  d_comp_d := by
    have h := fun m => LinearMap.congr_fun hd m
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.zero_apply] at h
    refine LinearMap.ext fun m => Prod.ext ?_ ?_
    · change A.d (A.d m.1) = 0
      exact A.d_d_apply m.1
    · change f (A.d m.1) + B.d (f m.1 + B.d m.2) = 0
      rw [map_add, B.d_d_apply, add_zero, add_comm]
      exact h m.1

theorem shift_d_eq_zero (M : BimoduleComplex k n) (a b : ℤ) (h : M.d = 0) :
    (M.shift a b).d = 0 := by
  change ((b.negOnePow : ℤ) : k) • M.d = 0
  rw [h, smul_zero]

theorem comp_add_comp_eq_zero (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hA : A.d = 0) (hB : B.d = 0) : B.d ∘ₗ f + f ∘ₗ A.d = 0 := by
  rw [hA, hB, LinearMap.zero_comp, LinearMap.comp_zero, add_zero]

end BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ)

/-- The multiplication map `R ⊗ R → R` from the tensor product over the invariants. -/
def mulMap (i : Fin (n - 1)) :
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k :=
  (Algebra.TensorProduct.lmul' (invariants k n i)
    (S := MvPolynomial (Fin n) k)).toLinearMap.restrictScalars k

theorem mulMap_tmul (i : Fin (n - 1)) (f g : MvPolynomial (Fin n) k) :
    mulMap k n i (f ⊗ₜ[invariants k n i] g) = f * g := by
  simp [mulMap]

theorem mulMap_mul (i : Fin (n - 1))
    (s t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    mulMap k n i (s * t) = mulMap k n i s * mulMap k n i t := by
  simp [mulMap]

theorem mulMap_mem (i : Fin (n - 1)) (a b : ℤ)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
    (ht : t ∈ (soergel k n i).piece a b) : mulMap k n i t ∈ (regular k n).piece (a + 1) b := by
  change t ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥) at ht
  change mulMap k n i t ∈ (if b = 0 then polyPiece k n (a + 1) else ⊥)
  by_cases hb : b = 0
  · simp only [hb, if_true] at ht ⊢
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
      rw [mulMap_tmul]
      have := mul_mem_polyPiece k n p (a + 1 - p) f g hf hg
      rwa [show p + (a + 1 - p) = a + 1 by ring] at this
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  · simp only [hb, if_false, Submodule.mem_bot] at ht ⊢
    simp [ht]

theorem tmul_one_eq_one_tmul (i : Fin (n - 1)) (s : MvPolynomial (Fin n) k)
    (hs : s ∈ invariants k n i) :
    s ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) = 1 ⊗ₜ[invariants k n i] s := by
  have h := TensorProduct.smul_tmul (R := invariants k n i) (⟨s, hs⟩ : invariants k n i)
    (1 : MvPolynomial (Fin n) k) (1 : MvPolynomial (Fin n) k)
  have h1 : (⟨s, hs⟩ : invariants k n i) • (1 : MvPolynomial (Fin n) k) = s := mul_one s
  rwa [h1] at h

theorem X_add_X_mem_invariants (i : Fin (n - 1)) :
    (MvPolynomial.X (lo n i) + MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) ∈
      invariants k n i := by
  rw [mem_invariants, swapVar, map_add, MvPolynomial.rename_X, MvPolynomial.rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]

theorem X_mul_X_mem_invariants (i : Fin (n - 1)) :
    (MvPolynomial.X (lo n i) * MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) ∈
      invariants k n i := by
  rw [mem_invariants, swapVar, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

theorem X_mem_invariants (i : Fin (n - 1)) (j : Fin n) (h1 : j ≠ lo n i) (h2 : j ≠ hi n i) :
    (MvPolynomial.X j : MvPolynomial (Fin n) k) ∈ invariants k n i := by
  rw [mem_invariants, swapVar, MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The element `x_lo ⊗ 1 - 1 ⊗ x_hi` of `R ⊗ R` over the invariants of the `i`-th simple
transposition. -/
def unitElement (i : Fin (n - 1)) :
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k :=
  MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1 - 1 ⊗ₜ[invariants k n i] MvPolynomial.X (hi n i)

theorem X_tmul_one_mul_unitElement (i : Fin (n - 1)) (j : Fin n) :
    (MvPolynomial.X j ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * unitElement k n i =
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] MvPolynomial.X j) * unitElement k n i := by
  have h1 := tmul_one_eq_one_tmul k n i _ (X_add_X_mem_invariants k n i)
  have h2 := tmul_one_eq_one_tmul k n i _ (X_mul_X_mem_invariants k n i)
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add (R := invariants k n i)] at h1
  have h2' : ((MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (1 : MvPolynomial (Fin n) k)) *
      ((MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (1 : MvPolynomial (Fin n) k)) =
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k)) *
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul (R := invariants k n i),
      Algebra.TensorProduct.tmul_mul_tmul (R := invariants k n i), mul_one]
    exact h2
  by_cases hlo : j = lo n i
  · subst hlo
    rw [unitElement]
    linear_combination (exp := 1)
      ((MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (1 : MvPolynomial (Fin n) k)) * h1 - h2'
  by_cases hhi : j = hi n i
  · subst hhi
    rw [unitElement]
    linear_combination (exp := 1)
      (-((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
        (MvPolynomial.X (hi n i) : MvPolynomial (Fin n) k))) * h1 + h2'
  · rw [tmul_one_eq_one_tmul k n i _ (X_mem_invariants k n i j hlo hhi)]

/-- The map `R → R ⊗ R` over the invariants sending `1` to `x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
def unitMap (i : Fin (n - 1)) :
    MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k where
  toFun f := (f ⊗ₜ[invariants k n i] 1) * unitElement k n i
  map_add' f g := by rw [add_tmul, add_mul]
  map_smul' c f := by rw [← smul_tmul', smul_mul_assoc]; rfl

theorem unitMap_apply (i : Fin (n - 1)) (f : MvPolynomial (Fin n) k) :
    unitMap k n i f = (f ⊗ₜ[invariants k n i] 1) * unitElement k n i := rfl

theorem unitMap_X_mul (i : Fin (n - 1)) (j : Fin n) (f : MvPolynomial (Fin n) k) :
    unitMap k n i (MvPolynomial.X j * f) =
      (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * unitMap k n i f := by
  rw [unitMap_apply, unitMap_apply, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem unitMap_X_mul' (i : Fin (n - 1)) (j : Fin n) (f : MvPolynomial (Fin n) k) :
    unitMap k n i (MvPolynomial.X j * f) =
      (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * unitMap k n i f := by
  rw [unitMap_apply, unitMap_apply, mul_left_comm, ← X_tmul_one_mul_unitElement, mul_left_comm,
    ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem unitMap_mem (i : Fin (n - 1)) (a b : ℤ) (f : MvPolynomial (Fin n) k)
    (hf : f ∈ (regular k n).piece a b) : unitMap k n i f ∈ (soergel k n i).piece (a + 1) b := by
  change f ∈ (if b = 0 then polyPiece k n a else ⊥) at hf
  change unitMap k n i f ∈ (if b = 0 then soergelPiece k n i (a + 1 + 1) else ⊥)
  by_cases hb : b = 0
  · simp only [hb, if_true] at hf ⊢
    rw [unitMap_apply, unitElement, mul_sub, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul]
    refine sub_mem ?_ ?_
    · refine Submodule.subset_span ⟨a + 1 + 1, _, 1, ?_, ?_, rfl⟩
      · rw [mul_comm, show a + 1 + 1 = a + 2 by ring]
        exact X_mul_mem_polyPiece k n _ a f hf
      · rw [sub_self]
        exact one_mem_polyPiece k n
    · refine Submodule.subset_span ⟨a, f, _, hf, ?_, rfl⟩
      rw [show a + 1 + 1 - a = 2 by ring]
      exact X_mem_polyPiece k n _
  · simp only [hb, if_false, Submodule.mem_bot] at hf ⊢
    simp [hf]

theorem mulMap_comp_xl (i : Fin (n - 1)) (j : Fin n) :
    mulMap k n i ∘ₗ (soergel k n i).xl j = (regular k n).xl j ∘ₗ mulMap k n i := by
  refine LinearMap.ext
    fun (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) => ?_
  change mulMap k n i (((MvPolynomial.X j : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
    (1 : MvPolynomial (Fin n) k)) * t) = MvPolynomial.X j * mulMap k n i t
  rw [mulMap_mul, mulMap_tmul, mul_one]

theorem mulMap_comp_xr (i : Fin (n - 1)) (j : Fin n) :
    mulMap k n i ∘ₗ (soergel k n i).xr j = (regular k n).xr j ∘ₗ mulMap k n i := by
  refine LinearMap.ext
    fun (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) => ?_
  change mulMap k n i (((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i]
    (MvPolynomial.X j : MvPolynomial (Fin n) k)) * t) = MvPolynomial.X j * mulMap k n i t
  rw [mulMap_mul, mulMap_tmul, one_mul]

theorem unitMap_comp_xl (i : Fin (n - 1)) (j : Fin n) :
    unitMap k n i ∘ₗ (regular k n).xl j = (soergel k n i).xl j ∘ₗ unitMap k n i :=
  LinearMap.ext fun f => unitMap_X_mul k n i j f

theorem unitMap_comp_xr (i : Fin (n - 1)) (j : Fin n) :
    unitMap k n i ∘ₗ (regular k n).xr j = (soergel k n i).xr j ∘ₗ unitMap k n i :=
  LinearMap.ext fun f => unitMap_X_mul' k n i j f

/-- The complex of a positive crossing in the normalisation of Elias and Hogancamp:
`B_i → R(1)`, with `B_i` in homological degree zero and the multiplication map. -/
def positiveEH (i : Fin (n - 1)) : BimoduleComplex k n :=
  BimoduleComplex.cone (soergel k n i) ((regular k n).shift (-1) 1) (mulMap k n i)
    ⟨mulMap_comp_xl k n i, mulMap_comp_xr k n i, fun a b m hm => by
      have h := mulMap_mem k n i _ _ m hm
      rwa [show a + 1 = a - -1 by ring, show b = b + 1 - 1 by ring] at h⟩
    (BimoduleComplex.comp_add_comp_eq_zero _ _ _ rfl (BimoduleComplex.shift_d_eq_zero _ _ _ rfl))

/-- The complex of a negative crossing in the normalisation of Elias and Hogancamp:
`R(-1) → B_i`, with `B_i` in homological degree zero and the map sending `1` to
`x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
def negativeEH (i : Fin (n - 1)) : BimoduleComplex k n :=
  BimoduleComplex.cone ((regular k n).shift 1 (-1)) (soergel k n i) (unitMap k n i)
    ⟨unitMap_comp_xl k n i, unitMap_comp_xr k n i, fun a b m hm => by
      have h := unitMap_mem k n i _ _ m hm
      rwa [show a - 1 + 1 = a by ring, show b - -1 = b + 1 by ring] at h⟩
    (BimoduleComplex.comp_add_comp_eq_zero _ _ _ (BimoduleComplex.shift_d_eq_zero _ _ _ rfl) rfl)

theorem mulMap_comp_shift_d (i : Fin (n - 1)) :
    let f : ((soergel k n i).shift 1 (-1)).carrier →ₗ[k] (regular k n).carrier := mulMap k n i
    (regular k n).d ∘ₗ f + f ∘ₗ ((soergel k n i).shift 1 (-1)).d = 0 :=
  BimoduleComplex.comp_add_comp_eq_zero _ _ _ (BimoduleComplex.shift_d_eq_zero _ _ _ rfl) rfl

/-- The complex of a positive crossing in the normalisation of Hogancamp and Mellit:
`B_i(-1) → R`, with `R` in homological degree zero and the multiplication map. -/
def positiveHM (i : Fin (n - 1)) : BimoduleComplex k n :=
  BimoduleComplex.cone ((soergel k n i).shift 1 (-1)) (regular k n) (mulMap k n i)
    ⟨mulMap_comp_xl k n i, mulMap_comp_xr k n i, fun a b m hm => by
      have h := mulMap_mem k n i _ _ m hm
      rwa [show a - 1 + 1 = a by ring, show b - -1 = b + 1 by ring] at h⟩
    (mulMap_comp_shift_d k n i)

theorem shift_d_comp_unitMap (i : Fin (n - 1)) :
    let f : (regular k n).carrier →ₗ[k] ((soergel k n i).shift (-1) 1).carrier := unitMap k n i
    ((soergel k n i).shift (-1) 1).d ∘ₗ f + f ∘ₗ (regular k n).d = 0 :=
  BimoduleComplex.comp_add_comp_eq_zero _ _ _ rfl (BimoduleComplex.shift_d_eq_zero _ _ _ rfl)

/-- The complex of a negative crossing in the normalisation of Hogancamp and Mellit:
`R → B_i(1)`, with `R` in homological degree zero and the map sending `1` to
`x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
def negativeHM (i : Fin (n - 1)) : BimoduleComplex k n :=
  BimoduleComplex.cone (regular k n) ((soergel k n i).shift (-1) 1) (unitMap k n i)
    ⟨unitMap_comp_xl k n i, unitMap_comp_xr k n i, fun a b m hm => by
      have h := unitMap_mem k n i _ _ m hm
      rwa [show a + 1 = a - -1 by ring, show b = b + 1 - 1 by ring] at h⟩
    (shift_d_comp_unitMap k n i)

/-- The Rouquier complex of a braid word in the normalisation of Elias and Hogancamp: the tensor
product over `R` of the complexes of its letters, `B_i → R(1)` for the generator `σ_i` and
`R(-1) → B_i` for its inverse, with `B_i` in homological degree zero; the empty word gives `R`.

See more: elias-hogancamp-torus-link-homology p.17
Convention: a word is a list of pairs `(i, e)`, with `(i, true)` the generator of the strands `i`, `i + 1` (counted from zero) and `(i, false)` its inverse; the maps are the multiplication `B_i → R` and `1 ↦ x_i ⊗ 1 - 1 ⊗ x_(i+1)`, which the source leaves implicit. -/
def rouquierEH (w : List (Fin (n - 1) × Bool)) : BimoduleComplex k n :=
  w.foldr (fun x M =>
    BimoduleComplex.tensor (if x.2 then positiveEH k n x.1 else negativeEH k n x.1) M)
    (regular k n)

/-- The Rouquier complex of a braid word in the normalisation of Hogancamp and Mellit: the tensor
product over `R` of the complexes of its letters, `B_i(-1) → R` for the generator `σ_i` and
`R → B_i(1)` for its inverse; the empty word gives `R`. In both complexes the term `R` is the one
in homological degree zero, so `B_i(-1)` is in degree `-1` and `B_i(1)` in degree `1`. This is
the placement for which, as in Remark 2.11 of the source, the shift by `Q^(-e) T^e`, with `e` the
exponent sum of the word, gives the complexes that have `B_i` in homological degree zero
(`Soergel.rouquierEH`), and for which a positive stabilisation leaves the Hochschild cohomology
unshifted, as in (2.3) there.

See more: hogancamp-mellit-torus-link-homology p.9
See more: hogancamp-mellit-torus-link-homology p.10
Convention: `R` is in degree 0 in both letters, forced by Remark 2.11 and (2.3) (no shift under positive stabilisation); maps `B_i → R` multiplication and `1 ↦ x_i ⊗ 1 - 1 ⊗ x_(i+1)`, implicit in the source; a word lists pairs `(i, e)`, `(i, true)` the generator of strands `i`, `i + 1`, counted from 0. -/
def rouquierHM (w : List (Fin (n - 1) × Bool)) : BimoduleComplex k n :=
  w.foldr (fun x M =>
    BimoduleComplex.tensor (if x.2 then positiveHM k n x.1 else negativeHM k n x.1) M)
    (regular k n)

end Soergel
