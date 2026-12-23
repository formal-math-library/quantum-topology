import Canon.Published3.PDG.Ground
import Mathlib.LinearAlgebra.Pi

/-!
# The indecomposable p-complexes

A p-complex over a field is a graded module over `H = k[∂] / (∂ᵖ)`. Up to shifts of the grading the
indecomposable ones are the quotients `V_i = H / (∂^(i+1))`, of dimension `i + 1`, for `i < p`.

## Main definition

* `Published3.PDG.indecomposable k δ i`: the p-complex `V_i`.
-/

noncomputable section

namespace Published3.PDG

universe u

variable (k : Type u) [CommRing k] {p : ℕ} [Fact p.Prime] (δ : ℤ)

/-- The endomorphism of `k v_0 ⊕ ⋯ ⊕ k v_n` with `v_l ↦ v_(l+1)` for `l < n` and `v_n ↦ 0`. -/
def nextVector (n : ℕ) : (Fin (n + 1) → k) →ₗ[k] Fin (n + 1) → k :=
  LinearMap.pi (Fin.cons 0 fun l => LinearMap.proj l.castSucc)

/-- The span of the `v_l` with `l δ = e`. -/
def vectorGrading (n : ℕ) (e : ℤ) : Submodule k (Fin (n + 1) → k) :=
  Submodule.pi Set.univ fun l => if (l : ℤ) * δ = e then ⊤ else ⊥

variable {k δ}

/-- A vector is homogeneous of degree `e` when only its coordinates `l` with `l δ = e` are nonzero.
-/
theorem mem_vectorGrading {n : ℕ} {e : ℤ} {x : Fin (n + 1) → k} :
    x ∈ vectorGrading k δ n e ↔ ∀ l : Fin (n + 1), (l : ℤ) * δ ≠ e → x l = 0 := by
  refine Submodule.mem_pi.trans (forall_congr' fun l => ?_)
  by_cases h : (l : ℤ) * δ = e <;> simp [h]

/-- The space is the direct sum of its pieces. -/
theorem isInternal_vectorGrading (n : ℕ) : DirectSum.IsInternal (vectorGrading k δ n) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun e => Submodule.disjoint_def.2 fun x hx hx' => funext fun l => ?_)
    (eq_top_iff.2 fun x _ => ?_)
  · by_cases h : (l : ℤ) * δ = e
    · have hle : (⨆ (j) (_ : j ≠ e), vectorGrading k δ n j) ≤
          LinearMap.ker (LinearMap.proj l : (Fin (n + 1) → k) →ₗ[k] k) :=
        iSup₂_le fun j hj y hy => mem_vectorGrading.1 hy l fun h' => hj (h'.symm.trans h)
      exact hle hx'
    · exact mem_vectorGrading.1 hx l h
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem ((l : ℤ) * δ) ?_
    exact mem_vectorGrading.2 fun l' h => Pi.single_eq_of_ne (fun h' => h (by rw [h'])) _

/-- The coordinates of the iterates of `v_l ↦ v_(l+1)`. -/
theorem nextVector_pow_apply (n j : ℕ) (x : Fin (n + 1) → k) (l : Fin (n + 1)) :
    (nextVector k n ^ j) x l = if h : j ≤ l then x ⟨l - j, by omega⟩ else 0 := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    induction l using Fin.cases with
    | zero => simp [nextVector]
    | succ l =>
      refine (ih l.castSucc).trans ?_
      simp

variable (k δ)

/-- **The p-complex** `V_i = k[∂] / (∂^(i+1))` for `i < p`: it has a basis `v_0, …, v_i`, in which
`v_l` has degree `l δ`, with `∂ v_l = v_(l+1)` for `l < i` and `∂ v_i = 0`.

See more: khovanov-qi-approach-categorification-some p.7
Convention: `k` is any commutative ring and `δ` any degree; in the source `k` is a field of characteristic `p` and `δ = 2`. -/
def indecomposable (i : Fin p) : PDG.Mod (ground k p δ) where
  carrier := Fin (i + 1) → k
  isModule := inferInstanceAs (Module k (Fin (i + 1) → k))
  isScalarTower := inferInstanceAs (IsScalarTower k k (Fin (i + 1) → k))
  grading := vectorGrading k δ i
  d := nextVector k i
  isInternal := isInternal_vectorGrading i
  smul_mem j e (a : k) x ha hx := by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [zero_add]
      exact Submodule.smul_mem _ a hx
    · have h0 : a = 0 := (Submodule.mem_bot k).1 ((if_neg hj : (if j = 0 then ⊤ else ⊥) = (⊥ :
        Submodule k k)) ▸ ha)
      rw [h0]
      exact (zero_smul k x).symm ▸ zero_mem _
  map_mem e x hx := mem_vectorGrading.2 fun l h => by
    induction l using Fin.cases with
    | zero => rfl
    | succ l =>
      refine mem_vectorGrading.1 hx l.castSucc fun h' => h ?_
      rw [← h', Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
  leibniz (a : k) x := ((map_smul (nextVector k i) a x).trans (zero_add _).symm).trans
    (congrArg (· + a • nextVector k i x) (zero_smul k x).symm)
  pow_eq_zero := LinearMap.ext fun x => funext fun l => by
    rw [nextVector_pow_apply, dif_neg (by omega)]
    rfl

/-- The basis vector `v_l` of `V_i`. -/
def basisVector {i : Fin p} (l : Fin (i + 1)) : (indecomposable k δ i).carrier :=
  (Pi.single l 1 : Fin (i + 1) → k)

end Published3.PDG
