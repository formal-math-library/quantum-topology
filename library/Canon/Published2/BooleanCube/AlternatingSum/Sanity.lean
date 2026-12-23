/-
Tests for the alternating sum over the vertices of a cube.
-/
import Canon.Clasper.SchemeBracket
import Canon.Published2.BooleanCube
import Canon.Published2.BooleanCube.AlternatingSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tests for the alternating sum over the vertices of a cube

The alternating sum of a function on a cube of one dimension more is the difference of the
alternating sums over two opposite faces, and that of a product of functions of one coordinate is
the product of their differences.  So the alternating sum of a function of degree less than the
dimension vanishes.  The brackets of schemes of claspers are alternating sums.
-/

namespace Published2.BooleanCube.AlternatingSumSanity

open Finset

variable {ι κ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [AddCommGroup A]

/-- Over a cube of dimension zero, a point, the sum is the value of the function. -/
theorem alternatingSum_of_isEmpty [IsEmpty ι] (f : (ι → Bool) → A) :
    alternatingSum f = f isEmptyElim := by
  simp [alternatingSum, Subsingleton.elim _ (isEmptyElim : ι → Bool)]

/-- **The two faces.**  The alternating sum is the difference of the sums over the face where the
first coordinate is `1` and over the face where it is `0`. -/
theorem alternatingSum_eq_sub {l : ℕ} (f : (Fin (l + 1) → Bool) → A) :
    alternatingSum f = alternatingSum (fun b => f (Fin.cons true b)) -
      alternatingSum fun b => f (Fin.cons false b) := by
  have h : ∀ (a : Bool) (b : Fin l → Bool), #{i | (Fin.cons a b : Fin (l + 1) → Bool) i = false} =
      #{i | b i = false} + if a then 0 else 1 := fun a b => by
    rw [Fin.card_filter_univ_succ]
    cases a <;> simp
  rw [alternatingSum, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, sub_eq_add_neg, alternatingSum, alternatingSum, ← sum_neg_distrib]
  simp only [Fin.consEquiv_apply, h]
  simp [pow_succ]
  rfl

/-- The order of the coordinates does not matter. -/
theorem alternatingSum_comp (f : (κ → Bool) → A) (σ : ι ≃ κ) :
    alternatingSum (fun b : ι → Bool => f (b ∘ σ.symm)) = alternatingSum f := by
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl Bool)) _ _ fun b => ?_
  congr 2
  exact card_equiv σ (by simp)

/-- **Products.**  The alternating sum of a product of functions of one coordinate is the product of
their differences. -/
theorem alternatingSum_prod {R : Type*} [CommRing R] (g : ι → Bool → R) :
    alternatingSum (fun b => ∏ i, g i (b i)) = ∏ i, (g i true - g i false) := by
  have h : ∀ i, g i true - g i false = ∑ c : Bool, (if c then 1 else -1) * g i c := fun i => by
    simp [sub_eq_add_neg]
  simp only [h, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib, prod_ite, prod_const]
  refine sum_congr rfl fun b _ => ?_
  simp

/-- The alternating sum is additive. -/
theorem alternatingSum_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → Bool) → A) :
    alternatingSum (fun b => ∑ k ∈ s, f k b) = ∑ k ∈ s, alternatingSum (f k) := by
  simp only [alternatingSum, smul_sum]
  exact sum_comm

/-- **Degree.**  The alternating sum of a function whose degree is less than the dimension of the
cube vanishes. -/
theorem alternatingSum_eq_zero {R : Type*} [CommRing R] {d : ℕ} {f : (ι → Bool) → R}
    (hf : f ∈ degreeLE ι R d) (hd : d < Fintype.card ι) : alternatingSum f = 0 := by
  obtain ⟨p, hp, rfl⟩ := hf
  have h : ∀ b : ι → Bool,
      (LinearMap.funLeft R R (fun (x : ι → Bool) (i : ι) => if x i then (1 : R) else 0) ∘ₗ
        MvPolynomial.evalₗ R ι) p b =
      ∑ m ∈ p.support, p.coeff m * ∏ i, (if b i then (1 : R) else 0) ^ m i :=
    fun b => MvPolynomial.eval_eq' _ _
  rw [funext h, alternatingSum_sum]
  refine sum_eq_zero fun m hm => ?_
  obtain ⟨i, hi⟩ : ∃ i, m i = 0 := by
    by_contra! hne
    have h1 := (MvPolynomial.le_totalDegree hm).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hp)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
    have h2 : ∑ _i : ι, 1 ≤ ∑ i, m i := sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.2 (hne i)
    rw [sum_const, card_univ, smul_eq_mul, mul_one] at h2
    omega
  have h1 := alternatingSum_prod fun i c => (if c then (1 : R) else 0) ^ m i
  rw [prod_eq_zero (mem_univ i) (by simp [hi])] at h1
  rw [alternatingSum] at h1 ⊢
  simp only [← mul_smul_comm, ← mul_sum, h1, mul_zero]

/-- **Brackets of schemes of claspers.**  The brackets of a scheme are the alternating sums of the
classes of the links `R b`, the results of surgery on the members `S i` of the scheme with
`b i = 1`. -/
theorem isSchemeBracket_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M]
    [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M} {l : ℕ}
    {γ : Clasper.Link I M P c} {S : Fin l → Clasper.GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Clasper.Link.Equivalent (I := I) (M := M) (P := P) (c := c)))} :
    γ.IsSchemeBracket S x ↔ ∃ (N : Fin l → Set M) (f : Fin l → M → M) (F : (Fin l → Bool) → M → M)
      (R : (Fin l → Bool) → Clasper.Link I M P c), Pairwise (fun i j => Disjoint (N i) (N j)) ∧
      (∀ i, (S i).carrier ⊆ N i ∧ (S i).IsSurgeryMap (f i) ∧ ∀ p, p ∉ N i → f i p = p) ∧
      (∀ b i, b i = true → ∀ p ∈ N i, F b p = f i p) ∧
      (∀ b p, (∀ i, b i = true → p ∉ N i) → F b p = p) ∧
      (∀ b, (∀ j t, (R b).arc j t = F b (γ.arc j t)) ∧
        ∀ j t, (R b).toFun j t = F b (γ.toFun j t)) ∧
      x = alternatingSum fun b => FreeAbelianGroup.of (Quot.mk _ (R b)) := by
  let e : (Fin l → Bool) ≃ Finset (Fin l) :=
    ⟨fun b => univ.filter fun i => b i = true, fun s i => decide (i ∈ s), fun b => by simp,
      fun s => by simp⟩
  have he : ∀ b i, i ∈ e b ↔ b i = true := fun b i => by simp [e]
  have hsum (R : Finset (Fin l) → Clasper.Link I M P c) :
      ∑ s : Finset (Fin l), (-1 : ℤ) ^ (l - s.card) • FreeAbelianGroup.of
        (Quot.mk (Clasper.Link.Equivalent (I := I) (M := M) (P := P) (c := c)) (R s)) =
      alternatingSum fun b => FreeAbelianGroup.of (Quot.mk _ (R (e b))) := by
    refine (Fintype.sum_equiv e _ _ fun b => ?_).symm
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin l))) fun i => b i = true
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h1
    congr 2
    exact Nat.eq_sub_of_add_eq' h1
  constructor
  · rintro ⟨N, f, F, R, h1, h2, h3, h4, h5, rfl⟩
    exact ⟨N, f, F ∘ e, R ∘ e, h1, h2, fun b i hi => h3 _ i ((he b i).2 hi),
      fun b p hp => h4 _ p fun i hi => hp i ((he b i).1 hi), fun b => h5 _, hsum R⟩
  · rintro ⟨N, f, F, R, h1, h2, h3, h4, h5, rfl⟩
    have he' : ∀ s i, e.symm s i = true ↔ i ∈ s := fun s i => by simp [e]
    refine ⟨N, f, F ∘ e.symm, R ∘ e.symm, h1, h2, fun s i hi => h3 _ i ((he' s i).2 hi),
      fun s p hp => h4 _ p fun i hi => hp i ((he' s i).1 hi), fun s => h5 _, ?_⟩
    rw [hsum]
    simp

end Published2.BooleanCube.AlternatingSumSanity
