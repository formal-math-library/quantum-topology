import Canon.Lemmas.Soergel.TwoStrandHomology

/-!
# The minimal complex of a power of the crossing on two strands

The Rouquier complex of the braid `σ^m` on two strands is homotopy equivalent to a complex with `m`
copies of the bimodule `B` and one of the polynomial ring, `Published3.twoStrandPower`.
`Published3.sequenceComplex` makes a complex of bimodules out of its terms and maps.
-/

open scoped TensorProduct

noncomputable section

namespace Published3

open Soergel Soergel.BimoduleComplex

namespace TwoStrandPower

/-- A product of internal direct sum decompositions with the same indices. -/
theorem isInternal_pi {k ι κ : Type*} [CommRing k] [DecidableEq ι] [Finite κ] {V : κ → Type*}
    [∀ l, AddCommGroup (V l)] [∀ l, Module k (V l)] (P : (l : κ) → ι → Submodule k (V l))
    (h : ∀ l, DirectSum.IsInternal (P l)) :
    DirectSum.IsInternal fun i => Submodule.pi Set.univ fun l => P l i := by
  classical
  cases nonempty_fintype κ
  refine Internal.isInternal_of_proj _ (eq_top_iff.2 fun v _ => ?_)
    (fun i => LinearMap.pi fun l => Internal.proj (P l) (h l) i ∘ₗ LinearMap.proj l) ?_ ?_
  · rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun l _ => ?_
    have hv : v l ∈ ⨆ i, P l i := by rw [(h l).submodule_iSup_eq_top]; trivial
    generalize v l = x at hv
    induction hv using Submodule.iSup_induction' with
    | mem i x hx =>
      refine Submodule.mem_iSup_of_mem i fun l' _ => ?_
      by_cases hl : l' = l
      · subst hl
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hl]
        exact zero_mem _
    | zero => rw [Pi.single_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [Pi.single_add]; exact add_mem hx hy
  · intro i v hv
    exact funext fun l => Internal.proj_of_mem (P l) (h l) (hv l trivial)
  · intro i j hij v hv
    exact funext fun l => Internal.proj_of_mem_ne (P l) (h l) hij (hv l trivial)

section Sequence

variable {k : Type} [CommRing k] {n : ℕ}

/-- The complex `C m → ⋯ → C 1 → C 0` of graded bimodules with the terms `C l` and the maps `f l`
from `C (l + 1)` to `C l`, where the terms are given with their places in the complex. -/
def sequenceComplex (C : ℕ → BimoduleComplex k n)
    (f : (l : ℕ) → (C (l + 1)).carrier →ₗ[k] (C l).carrier)
    (hf : ∀ l, (C (l + 1)).IsHom (C l) 1 (f l)) (hff : ∀ l, f l ∘ₗ f (l + 1) = 0) (m : ℕ) :
    BimoduleComplex k n where
  carrier := (l : Fin (m + 1)) → (C l).carrier
  xl i := LinearMap.pi fun l => (C l).xl i ∘ₗ LinearMap.proj l
  xr i := LinearMap.pi fun l => (C l).xr i ∘ₗ LinearMap.proj l
  xl_comm i j := LinearMap.ext fun v => funext fun l => (C l).xl_comm_apply i j (v l)
  xr_comm i j := LinearMap.ext fun v => funext fun l => (C l).xr_comm_apply i j (v l)
  xl_xr_comm i j := LinearMap.ext fun v => funext fun l => (C l).xl_xr_comm_apply i j (v l)
  piece a b := Submodule.pi Set.univ fun l : Fin (m + 1) => (C l).piece a b
  isInternal := isInternal_pi (fun (l : Fin (m + 1)) (p : ℤ × ℤ) => (C l).piece p.1 p.2)
    fun l => (C l).isInternal
  xl_mem i a b v hv := fun l _ => (C l).xl_mem i a b (v l) (hv l trivial)
  xr_mem i a b v hv := fun l _ => (C l).xr_mem i a b (v l) (hv l trivial)
  d := LinearMap.pi fun l => if h : l.1 < m then
    f l ∘ₗ LinearMap.proj (⟨l + 1, Nat.succ_lt_succ h⟩ : Fin (m + 1)) else 0
  d_xl i := by
    refine LinearMap.ext fun v => funext fun l => ?_
    by_cases h : l.1 < m
    · simpa [h] using LinearMap.congr_fun ((hf l).1 i) (v ⟨l + 1, Nat.succ_lt_succ h⟩)
    · simp [h]
  d_xr i := by
    refine LinearMap.ext fun v => funext fun l => ?_
    by_cases h : l.1 < m
    · simpa [h] using LinearMap.congr_fun ((hf l).2.1 i) (v ⟨l + 1, Nat.succ_lt_succ h⟩)
    · simp [h]
  d_mem a b v hv := fun l _ => by
    by_cases h : l.1 < m
    · simpa [h] using (hf l).2.2 a b _ (hv ⟨l + 1, Nat.succ_lt_succ h⟩ trivial)
    · simp [h]
  d_comp_d := by
    refine LinearMap.ext fun v => funext fun l => ?_
    by_cases h : l.1 < m
    · by_cases h' : l.1 + 1 < m
      · simpa [h, h'] using LinearMap.congr_fun (hff l) (v ⟨l + 1 + 1, Nat.succ_lt_succ h'⟩)
      · simp [h, h']
    · simp [h]

/-- The components of the differential of the complex with given terms and maps. -/
theorem sequenceComplex_d_apply (C : ℕ → BimoduleComplex k n)
    (f : (l : ℕ) → (C (l + 1)).carrier →ₗ[k] (C l).carrier)
    (hf : ∀ l, (C (l + 1)).IsHom (C l) 1 (f l)) (hff : ∀ l, f l ∘ₗ f (l + 1) = 0) (m : ℕ)
    (v : (l : Fin (m + 1)) → (C l).carrier) (l : Fin (m + 1)) :
    (sequenceComplex C f hf hff m).d v l =
      if h : l.1 < m then f l (v ⟨l + 1, Nat.succ_lt_succ h⟩) else 0 := by
  change (if h : l.1 < m then f l ∘ₗ LinearMap.proj (⟨l + 1, Nat.succ_lt_succ h⟩ : Fin (m + 1))
    else 0) v = _
  by_cases h : l.1 < m <;> simp [h]

end Sequence

variable (k : Type) [CommRing k]

/-- The terms of the minimal complex of a power of the crossing, counted from the right: `R`,
`B(-1)`, `B(-3)`, `B(-5)`, …, in the homological degrees `0`, `-1`, `-2`, `-3`, …. -/
def powerTerm : ℕ → BimoduleComplex k 2
  | 0 => regular k 2
  | l + 1 => (soergel k 2 0).shift (2 * l + 1) (-1 - l)

/-- The maps of the minimal complex of a power of the crossing, counted from the right: the
multiplication `B → R`, and then alternately the multiplications by `x_0 ⊗ 1 - 1 ⊗ x_0` and by
`x_0 ⊗ 1 - 1 ⊗ x_1`. -/
def powerMap : (l : ℕ) → (powerTerm k (l + 1)).carrier →ₗ[k] (powerTerm k l).carrier
  | 0 => mulMap k 2 0 ∘ₗ (unshift (soergel k 2 0) _ _).toLinearMap
  | l + 1 => (unshift (soergel k 2 0) _ _).symm.toLinearMap ∘ₗ
      ((soergel k 2 0).xl 0 - (soergel k 2 0).xr (if Even l then 0 else 1)) ∘ₗ
        (unshift (soergel k 2 0) _ _).toLinearMap

/-- Between two shifts of one complex, a map that raises the internal degree by two. -/
theorem isBimodHom_shift_shift {n : ℕ} {M : BimoduleComplex k n} {f : M.carrier →ₗ[k] M.carrier}
    (hf : IsBimodHom M M 2 0 f) (a b a' b' : ℤ) (ha : a = a' + 2) (hb : b' = b + 1) :
    IsBimodHom (M.shift a b) (M.shift a' b') 0 1
      ((unshift M a' b').symm.toLinearMap ∘ₗ f ∘ₗ (unshift M a b).toLinearMap) :=
  ((isBimodHom_unshift_symm M a' b').comp (hf.comp (isBimodHom_unshift M a b))).congr_deg
    (by omega) (by omega)

/-- The map `m ↦ x m - m y`, for two variables `x` and `y`, is a map of bimodules of bidegree `(2,
0)`. -/
theorem isBimodHom_xl_sub_xr {n : ℕ} (M : BimoduleComplex k n) (i j : Fin n) :
    IsBimodHom M M 2 0 (M.xl i - M.xr j) where
  xl l m := by
    simp only [LinearMap.sub_apply, map_sub, M.xl_xr_comm_apply l j, M.xl_comm_apply l i]
  xr l m := by
    simp only [LinearMap.sub_apply, map_sub, M.xr_comm_apply l j, M.xl_xr_comm_apply i l]
  mem p q m hm := by
    rw [add_zero]
    exact sub_mem (M.xl_mem i p q m hm) (M.xr_mem j p q m hm)

/-- The maps between the terms are maps of bimodules that raise the homological degree by one. -/
theorem isHom_powerMap (l : ℕ) :
    (powerTerm k (l + 1)).IsHom (powerTerm k l) 1 (powerMap k l) := by
  cases l with
  | zero =>
    exact (isBimodHom_zero_iff_isHom 1 _).1 (((Crossing.isBimodHom_mulMap k 2 0).comp
      (isBimodHom_unshift (soergel k 2 0) _ _)).congr_deg (by norm_num) (by norm_num))
  | succ l =>
    exact (isBimodHom_zero_iff_isHom 1 _).1 (isBimodHom_shift_shift k
      (isBimodHom_xl_sub_xr k (soergel k 2 0) 0 (if Even l then 0 else 1)) _ _ _ _
      (by push_cast; ring) (by push_cast; ring))

/-- The two kinds of maps between neighbouring bimodules `B` compose to zero. -/
theorem step_step (b : (soergel k 2 0).carrier) {i j : Fin 2} (hij : i ≠ j) :
    ((soergel k 2 0).xl 0 - (soergel k 2 0).xr i)
      (((soergel k 2 0).xl 0 - (soergel k 2 0).xr j) b) = 0 := by
  let A := MvPolynomial (Fin 2) k ⊗[invariants k 2 0] MvPolynomial (Fin 2) k
  let l (p : MvPolynomial (Fin 2) k) : A := p ⊗ₜ 1
  let r (p : MvPolynomial (Fin 2) k) : A := 1 ⊗ₜ p
  have hs : r (.X i) + r (.X j) = l (.X 0) + l (.X 1) := by
    have h : l (.X 0 + .X 1) = r (.X 0 + .X 1) :=
      tmul_one_eq_one_tmul k 2 0 _ (X_add_X_mem_invariants k 2 0)
    have h' : r (.X i) + r (.X j) = r (.X 0 + .X 1) := by
      rw [← TensorProduct.tmul_add]
      congr 1
      fin_cases i <;> fin_cases j <;> simp_all [add_comm]
    rw [h', ← h, ← TensorProduct.add_tmul]
  have hp : r (.X i) * r (.X j) = l (.X 0) * l (.X 1) := by
    have h : l (.X 0 * .X 1) = r (.X 0 * .X 1) :=
      tmul_one_eq_one_tmul k 2 0 _ (X_mul_X_mem_invariants k 2 0)
    have h' : r (.X i) * r (.X j) = r (.X 0 * .X 1) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      congr 1
      fin_cases i <;> fin_cases j <;> simp_all [mul_comm]
    rw [h', ← h, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  obtain ⟨t, rfl⟩ : ∃ t : A, t = b := ⟨b, rfl⟩
  change l (.X 0) * (l (.X 0) * t - r (.X j) * t) - r (.X i) * (l (.X 0) * t - r (.X j) * t) = 0
  linear_combination -(l (.X 0) * t) * hs + t * hp

/-- The multiplication vanishes on the multiples of `x_0 ⊗ 1 - 1 ⊗ x_0`. -/
theorem mulMap_step (b : (soergel k 2 0).carrier) :
    mulMap k 2 0 (((soergel k 2 0).xl 0 - (soergel k 2 0).xr 0) b) = 0 :=
  (map_sub (mulMap k 2 0) _ _).trans (sub_eq_zero.2
    (((Crossing.isBimodHom_mulMap k 2 0).xl 0 b).trans
      ((Crossing.isBimodHom_mulMap k 2 0).xr 0 b).symm))

/-- Two successive maps compose to zero. -/
theorem powerMap_comp_powerMap (l : ℕ) : powerMap k l ∘ₗ powerMap k (l + 1) = 0 := by
  cases l with
  | zero =>
    exact LinearMap.ext fun b => mulMap_step k (unshift (soergel k 2 0) _ _ b)
  | succ l =>
    refine LinearMap.ext fun b => ?_
    exact step_step k _ (by by_cases h : Even l <;> simp [Nat.even_add_one, h])

end TwoStrandPower

open TwoStrandPower in
/-- The minimal complex `B(1 - 2m) → ⋯ → B(-3) → B(-1) → R` of the braid `σ^m` on two strands. The
last map is the multiplication; before it come alternately the multiplications by `x_0 ⊗ 1 - 1 ⊗
x_0` and by `x_0 ⊗ 1 - 1 ⊗ x_1`.

See more: gorsky-hogancamp-hilbert-schemes-y p.47
See more: elias-hogancamp-torus-link-homology p.21
Convention: `R` is in homological degree zero, as for the crossing `B(-1) → R`; the sources put the leftmost term there, a shift by `m` in both degrees. The map before the multiplication is `x_0 ⊗ 1 - 1 ⊗ x_0`, as in the second source; the first prints the other one there, but then the composite is not zero. -/
def twoStrandPower (k : Type) [CommRing k] (m : ℕ) : BimoduleComplex k 2 :=
  sequenceComplex (powerTerm k) (powerMap k) (isHom_powerMap k) (powerMap_comp_powerMap k) m

end Published3
