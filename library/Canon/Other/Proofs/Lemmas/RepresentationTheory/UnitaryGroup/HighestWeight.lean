import Canon.Other.Proofs.Lemmas.RepresentationTheory.UnitaryGroup.TensorPower
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Highest weight subspaces of tensor powers

For column lengths `len j ≤ a` the tensor power of `ℂ ^ a` over the cells contains, among the
tensors alternating in each column, a single line of the highest weight. The orbit of this line
under the unitary group spans a subspace with scalar commutant.

## Main results

* `Canon.UnitaryGroup.eq_smul_highestVector`
* `Canon.UnitaryGroup.exists_orbit_basis`
-/

noncomputable section

namespace Canon.UnitaryGroup

open Matrix Function

variable {a M : ℕ} {len : Fin M → ℕ}

/-- The cells of a diagram with columns of the lengths `len`. -/
abbrev Cell (len : Fin M → ℕ) : Type := Σ j : Fin M, Fin (len j)

/-- A tensor is alternating in each column. -/
def IsColumnAlternating (f : (Cell len → Fin a) → ℂ) : Prop :=
  ∀ (j : Fin M) (s t : Fin (len j)), s ≠ t →
    ∀ φ, f (φ ∘ Equiv.swap (⟨j, s⟩ : Cell len) ⟨j, t⟩) = -f φ

/-- The weight of a tuple: the number of cells carrying each index. -/
def tupleWeight (φ : Cell len → Fin a) : Fin a →₀ ℕ :=
  ∑ c, Finsupp.single (φ c) 1

theorem tupleWeight_apply (φ : Cell len → Fin a) (r : Fin a) :
    tupleWeight φ r = ∑ c, if φ c = r then 1 else 0 := by
  simp [tupleWeight, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem sum_tupleWeight (φ : Cell len → Fin a) (S : Finset (Fin a)) :
    ∑ r ∈ S, tupleWeight φ r =
      ∑ j : Fin M, (Finset.univ.filter fun s : Fin (len j) => φ ⟨j, s⟩ ∈ S).card := by
  simp only [tupleWeight_apply]
  rw [Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_ite_eq S _ _

/-- The tuple of the highest weight: each cell carries its row. -/
def highestTuple (h : ∀ j, len j ≤ a) (c : Cell len) : Fin a :=
  Fin.castLE (h c.1) c.2

/-- The tensor of the highest weight. -/
def highestVector (h : ∀ j, len j ≤ a) (φ : Cell len → Fin a) : ℂ :=
  ∏ j, det (of fun s s' : Fin (len j) => if φ ⟨j, s⟩ = highestTuple h ⟨j, s'⟩ then (1 : ℂ) else 0)

namespace IsColumnAlternating

variable {f : (Cell len → Fin a) → ℂ}

theorem injective_of_ne_zero (hf : IsColumnAlternating f) {φ : Cell len → Fin a} (hφ : f φ ≠ 0)
    (j : Fin M) : Injective fun s : Fin (len j) => φ ⟨j, s⟩ := by
  intro s t hst
  by_contra hne
  have h : φ ∘ Equiv.swap (⟨j, s⟩ : Cell len) ⟨j, t⟩ = φ := funext fun c => by
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · subst h₁; exact hst.symm
    · subst h₂; exact hst
    · rfl
  have e := hf j s t hne φ
  rw [h] at e
  exact hφ (by linear_combination e / 2)

theorem sum_tupleWeight_le (hf : IsColumnAlternating f) {φ : Cell len → Fin a} (hφ : f φ ≠ 0)
    (S : Finset (Fin a)) :
    ∑ r ∈ S, tupleWeight φ r ≤ ∑ j, min (len j) S.card := by
  rw [sum_tupleWeight]
  refine Finset.sum_le_sum fun j _ => le_min ?_ ?_
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
  · exact Finset.card_le_card_of_injOn (fun s => φ ⟨j, s⟩) (fun s hs => by simpa using hs)
      (hf.injective_of_ne_zero hφ j).injOn

end IsColumnAlternating

theorem sum_tupleWeight_highestTuple (h : ∀ j, len j ≤ a) (k : ℕ) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin a => (r : ℕ) < k), tupleWeight (highestTuple h) r =
      ∑ j, min (len j) k := by
  rw [sum_tupleWeight]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [highestTuple, Fin.card_filter_val_lt, min_comm]

theorem highestVector_isColumnAlternating (h : ∀ j, len j ≤ a) :
    IsColumnAlternating (highestVector h) := by
  intro j s t hst φ
  simp only [highestVector]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← neg_mul]
  congr 1
  · have hs (u : Fin (len j)) : Equiv.swap (⟨j, s⟩ : Cell len) ⟨j, t⟩ ⟨j, u⟩ =
        ⟨j, Equiv.swap s t u⟩ := by
      simp only [Equiv.swap_apply_def, Sigma.mk.injEq, heq_eq_eq, true_and]
      split_ifs <;> rfl
    have := det_permute (Equiv.swap s t)
      (of fun s s' : Fin (len j) => if φ ⟨j, s⟩ = highestTuple h ⟨j, s'⟩ then (1 : ℂ) else 0)
    simpa [Equiv.Perm.sign_swap hst, hs, submatrix] using this
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hne := Finset.ne_of_mem_erase hi
    congr 2
    funext u u'
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp [hne]) (by simp [hne])]

theorem highestVector_highestTuple (h : ∀ j, len j ≤ a) :
    highestVector h (highestTuple h) = 1 := by
  refine Finset.prod_eq_one fun j _ => ?_
  rw [show (of fun s s' : Fin (len j) => if highestTuple h ⟨j, s⟩ = highestTuple h ⟨j, s'⟩
      then (1 : ℂ) else 0) = 1 by ext; simp [highestTuple, one_apply, Fin.ext_iff], det_one]

theorem tupleWeight_eq_of_highestVector_ne_zero (h : ∀ j, len j ≤ a) {φ : Cell len → Fin a}
    (hφ : highestVector h φ ≠ 0) : tupleWeight φ = tupleWeight (highestTuple h) := by
  have hex (j : Fin M) (s : Fin (len j)) : ∃ t, φ ⟨j, s⟩ = highestTuple h ⟨j, t⟩ := by
    by_contra hne
    push Not at hne
    exact hφ (Finset.prod_eq_zero (Finset.mem_univ j)
      (det_eq_zero_of_row_eq_zero s fun t => by simp [hne t]))
  choose τ hτ using hex
  have hb (j : Fin M) : Bijective (τ j) := Finite.injective_iff_bijective.1 fun s t hst =>
    (highestVector_isColumnAlternating h).injective_of_ne_zero hφ j
      (by simp only [hτ, hst])
  simp only [tupleWeight, Fintype.sum_sigma, hτ]
  exact Finset.sum_congr rfl fun j _ =>
    (hb j).sum_comp fun t => Finsupp.single (highestTuple h ⟨j, t⟩) 1

theorem tupleWeight_lt_len (h : ∀ j, len j ≤ a) {φ : Cell len → Fin a}
    (hφ : ∀ j, Injective fun s : Fin (len j) => φ ⟨j, s⟩)
    (hw : tupleWeight φ = tupleWeight (highestTuple h)) (c : Cell len) :
    (φ c : ℕ) < len c.1 := by
  obtain ⟨j₀, s₀⟩ := c
  set S := Finset.univ.filter fun r : Fin a => (r : ℕ) < len j₀
  have hS : S.card = len j₀ := by simp [S, Fin.card_filter_val_lt, h j₀]
  have hsum : ∑ j, (Finset.univ.filter fun s : Fin (len j) => φ ⟨j, s⟩ ∈ S).card =
      ∑ j, min (len j) (len j₀) := by
    rw [← sum_tupleWeight, hw, sum_tupleWeight_highestTuple h]
  have hle (j : Fin M) : (Finset.univ.filter fun s : Fin (len j) => φ ⟨j, s⟩ ∈ S).card ≤
      min (len j) (len j₀) :=
    le_min ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))
      (hS ▸ Finset.card_le_card_of_injOn (fun s => φ ⟨j, s⟩) (fun s hs => by simpa using hs)
        (hφ j).injOn)
  have := (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 hsum j₀ (Finset.mem_univ _)
  rw [min_self] at this
  have := Finset.card_eq_iff_eq_univ _ |>.1 (this.trans (Fintype.card_fin _).symm)
  simpa [S] using (Finset.eq_univ_iff_forall.1 this) s₀

/-- The alternating tensors of the highest weight form a line. -/
theorem eq_smul_highestVector (h : ∀ j, len j ≤ a) {f : (Cell len → Fin a) → ℂ}
    (hf : IsColumnAlternating f)
    (hw : ∀ φ, f φ ≠ 0 → tupleWeight φ = tupleWeight (highestTuple h)) :
    f = f (highestTuple h) • highestVector h := by
  set g := f - f (highestTuple h) • highestVector h with hg
  have hga : IsColumnAlternating g := fun j s t hst φ => by
    simp [hg, hf j s t hst φ, highestVector_isColumnAlternating h j s t hst φ]
    ring
  have hgw (φ) (hφ : g φ ≠ 0) : tupleWeight φ = tupleWeight (highestTuple h) := by
    by_contra hne
    refine hφ ?_
    simp [hg, not_imp_comm.1 (hw φ) hne,
      not_imp_comm.1 (tupleWeight_eq_of_highestVector_ne_zero h) hne]
  suffices hzero : ∀ n (φ : Cell len → Fin a),
      (Finset.univ.filter fun c => φ c ≠ highestTuple h c).card ≤ n → g φ = 0 by
    funext φ
    exact sub_eq_zero.1 (hzero _ φ le_rfl)
  intro n
  induction n with
  | zero =>
    intro φ hφ
    have : φ = highestTuple h := funext fun c => by_contra fun hc =>
      Finset.card_ne_zero.2 ⟨c, by simpa using hc⟩ (Nat.le_zero.1 hφ)
    simp [hg, this, highestVector_highestTuple]
  | succ n ih =>
    intro φ hφ
    by_contra hne
    have hinj := hga.injective_of_ne_zero hne
    obtain ⟨⟨j, s⟩, hs⟩ : ∃ c, φ c ≠ highestTuple h c := by
      by_contra hall
      push Not at hall
      exact hne (ih φ (by simp [hall]))
    set t : Fin (len j) := ⟨φ ⟨j, s⟩, tupleWeight_lt_len h hinj (hgw φ hne) ⟨j, s⟩⟩ with ht
    have hts : s ≠ t := fun e => hs 
      (Fin.ext (show (φ ⟨j, s⟩ : ℕ) = (s : ℕ) from congrArg Fin.val e.symm))
    have hφt : φ ⟨j, t⟩ ≠ highestTuple h ⟨j, t⟩ := fun e =>
      hts (hinj j (show φ ⟨j, s⟩ = φ ⟨j, t⟩ from Fin.ext (by rw [e]; rfl)))
    refine hne (neg_eq_zero.1 ((hga j s t hts φ).symm.trans (ih _ ?_)))
    refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hφ)
    refine Finset.ssubset_iff_of_subset (fun c hc => ?_) |>.2 ⟨⟨j, t⟩, by simpa using hφt, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hc ⊢
      rcases eq_or_ne c ⟨j, s⟩ with rfl | hcs
      · exact hs
      rcases eq_or_ne c ⟨j, t⟩ with rfl | hct
      · exact hφt
      rwa [Equiv.swap_apply_of_ne_of_ne hcs hct] at hc
    · simp [highestTuple, ht, Fin.ext_iff]

/-- A matrix unchanged by permutations of the cells preserves alternating tensors. -/
theorem IsColumnAlternating.mulVec {A : Matrix (Cell len → Fin a) (Cell len → Fin a) ℂ}
    (hA : ∀ (σ : Equiv.Perm (Cell len)) φ ψ, A (φ ∘ σ) (ψ ∘ σ) = A φ ψ)
    {f : (Cell len → Fin a) → ℂ} (hf : IsColumnAlternating f) :
    IsColumnAlternating (A *ᵥ f) := by
  intro j s t hst φ
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_neg_distrib]
  set σ := Equiv.swap (⟨j, s⟩ : Cell len) ⟨j, t⟩
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun ψ => ?_
  show A (φ ∘ σ) ψ * f ψ = -(A φ (ψ ∘ σ) * f (ψ ∘ σ))
  have hσ : (ψ ∘ σ) ∘ σ = ψ := funext fun c => congrArg ψ (Equiv.swap_apply_self _ _ c)
  rw [hf j s t hst ψ, mul_neg, neg_neg, ← hA σ φ (ψ ∘ σ), hσ]

/-- An orthonormal basis, as the columns of a matrix, of the span of the orbit of the highest
vector. -/
theorem exists_orbit_basis (h : ∀ j, len j ≤ a) :
    ∃ (d : ℕ) (B : Matrix (Cell len → Fin a) (Fin d) ℂ), Bᴴ * B = 1 ∧
      (∀ k, IsColumnAlternating fun φ => B φ k) ∧
      (B * Bᴴ) *ᵥ highestVector h = highestVector h ∧
      (∀ g ∈ unitaryGroup (Fin a) ℂ, Commute (B * Bᴴ) (slotMatrix fun _ : Cell len => g)) ∧
      ∀ (A : Matrix (Cell len → Fin a) (Cell len → Fin a) ℂ) (c : ℂ),
        (∀ g ∈ unitaryGroup (Fin a) ℂ,
          A *ᵥ (slotMatrix (fun _ : Cell len => g) *ᵥ highestVector h) =
            c • (slotMatrix (fun _ : Cell len => g) *ᵥ highestVector h)) →
          A * B = c • B := by
  let K : Matrix (Fin a) (Fin a) ℂ → Matrix (Cell len → Fin a) (Cell len → Fin a) ℂ :=
    fun g => slotMatrix fun _ => g
  let V : Submodule ℂ (EuclideanSpace ℂ (Cell len → Fin a)) := Submodule.span ℂ
    (Set.range fun g : unitaryGroup (Fin a) ℂ => WithLp.toLp 2 (K g *ᵥ highestVector h))
  let b := stdOrthonormalBasis ℂ V
  let B : Matrix (Cell len → Fin a) (Fin (Module.finrank ℂ V)) ℂ :=
    of fun φ k => (b k : EuclideanSpace ℂ (Cell len → Fin a)) φ
  have hfix (x : EuclideanSpace ℂ (Cell len → Fin a)) (hx : x ∈ V) :
      (B * Bᴴ) *ᵥ x.ofLp = x.ofLp := by
    refine Eq.trans ?_ (congrArg (fun y : V => (y : EuclideanSpace ℂ (Cell len → Fin a)).ofLp)
      (b.sum_repr' ⟨x, hx⟩))
    funext φ
    rw [← mulVec_mulVec]
    simp only [B, mulVec, dotProduct, conjTranspose_apply, of_apply, Submodule.coe_sum,
      SetLike.val_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    exact congrArg (· * _) (Finset.sum_congr rfl fun ψ _ => mul_comm _ _)
  have hK (g : Matrix (Fin a) (Fin a) ℂ) (hg : g ∈ unitaryGroup (Fin a) ℂ)
      (x : EuclideanSpace ℂ (Cell len → Fin a)) (hx : x ∈ V) :
      toEuclideanLin (K g) x ∈ V := by
    suffices V ≤ V.comap (toEuclideanLin (K g)) from this hx
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g', rfl⟩
    refine Submodule.subset_span ⟨⟨g, hg⟩ * g', ?_⟩
    simp [K, toLpLin_apply, mulVec_mulVec, slotMatrix_mul, Pi.mul_def]
  refine ⟨_, B, ?_, fun k => ?_, ?_, fun g hg => ?_, fun A c hA => ?_⟩
  · ext k l
    rw [mul_apply, one_apply, ← orthonormal_iff_ite.1 b.orthonormal k l, Submodule.coe_inner,
      PiLp.inner_apply]
    exact Finset.sum_congr rfl fun ψ _ => mul_comm _ _
  · suffices ∀ x ∈ V, IsColumnAlternating x.ofLp from this _ (b k).2
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact (highestVector_isColumnAlternating h).mulVec fun σ φ ψ =>
        slotMatrix_comp_perm (fun _ => (g : Matrix (Fin a) (Fin a) ℂ)) σ φ ψ
    | zero => intro j s t hst φ; simp
    | add x y _ _ hx hy => intro j s t hst φ; simp [hx j s t hst φ, hy j s t hst φ]; ring
    | smul c x _ hx => intro j s t hst φ; simp [hx j s t hst φ]
  · refine hfix (WithLp.toLp 2 (highestVector h)) (Submodule.subset_span ⟨1, ?_⟩)
    simp [K, show (fun _ : Cell len => (1 : Matrix (Fin a) (Fin a) ℂ)) = 1 from rfl, slotMatrix_one]
  · have hPK (g' : Matrix (Fin a) (Fin a) ℂ) (hg' : g' ∈ unitaryGroup (Fin a) ℂ) :
        B * Bᴴ * (K g' * (B * Bᴴ)) = K g' * (B * Bᴴ) := by
      rw [← Matrix.mul_assoc (B * Bᴴ), ← Matrix.mul_assoc (B * Bᴴ * K g'),
        ← Matrix.mul_assoc (K g')]
      congr 1
      ext φ k
      exact congrFun (by simpa [mulVec_mulVec] using hfix _ (hK g' hg' _ (b k).2)) φ
    have h1 := congrArg Matrix.conjTranspose (hPK gᴴ (Unitary.star_mem hg))
    have h2 := hPK g hg
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, K, slotMatrix_conjTranspose] at h1
    exact h1.symm.trans ((Matrix.mul_assoc _ _ _).trans h2)
  · have hV (x : EuclideanSpace ℂ (Cell len → Fin a)) (hx : x ∈ V) :
        toEuclideanLin A x = c • x := by
      suffices V ≤ LinearMap.eqLocus (toEuclideanLin A) (c • LinearMap.id) from this hx
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, rfl⟩
      simp [toLpLin_apply, K, hA g g.2]
    ext φ k
    have := congrArg (fun x : EuclideanSpace ℂ (Cell len → Fin a) => x φ) (hV _ (b k).2)
    simpa [B, mul_apply, toLpLin_apply, mulVec, dotProduct] using this

end Canon.UnitaryGroup
