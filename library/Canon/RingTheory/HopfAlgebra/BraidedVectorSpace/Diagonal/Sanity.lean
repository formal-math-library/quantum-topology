import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace.Diagonal
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.Data.Finsupp.Pointwise

namespace Given_d3f5de9e

namespace Pinned

/-- The Cartan matrix of type `A₂`. -/
def cartanA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The unit `2` of `ℚ`; it has infinite order. -/
def two : ℚˣ := Units.mk0 2 (by norm_num)

/-- The braided vector space of Cartan type `A₂` at `q = 2`: basis `x₀, x₁` and braiding `c(xᵢ ⊗ xⱼ) = 2 ^ aᵢⱼ • (xⱼ ⊗ xᵢ)`. -/
noncomputable def B : BraidedVectorSpace ℚ (Fin 2 →₀ ℚ) :=
  BraidedVectorSpace.cartanType cartanA2 (fun _ => 1) two

/-- The braiding matrix `(2 ^ aᵢⱼ)`. -/
def q : Matrix (Fin 2) (Fin 2) ℚ := !![4, 1 / 2; 1 / 2, 4]

end Pinned

namespace GivenExample

def target : Prop :=
  (∃ D : Pinned.B.DiagonalBasis (Fin 2),
      (∀ i, D.basis i = Finsupp.single i 1) ∧ D.matrix = Pinned.q) ∧
    (∃ G : Pinned.B.GroupTypeBasis (Fin 2),
      (∀ i, G.basis i = Finsupp.single i 1) ∧
        ∀ i j, G.g i (Finsupp.single j 1) = Pinned.q i j • Finsupp.single j 1) ∧
    Pinned.q.IsCartanTypeWith Pinned.cartanA2 ∧
    Pinned.q.IsBraidingIndecomposable ∧
    (∀ D : Pinned.B.DiagonalBasis (Fin 2), D.matrix = Pinned.q) ∧
    ¬ (Matrix.of fun _ _ : Fin 2 => (1 : ℚ)).IsCartanType

end GivenExample

namespace GivenExample

open TensorProduct

/-- The scalar matrix of `Pinned.B`, read in `ℚ`, is `Pinned.q`. -/
theorem cartan_val (i j : Fin 2) :
    ((Matrix.cartanBraiding Pinned.cartanA2 (fun _ => 1) Pinned.two i j : ℚˣ) : ℚ) =
      Pinned.q i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cartanBraiding, Pinned.cartanA2, Pinned.two, Pinned.q] <;> norm_num

/-- Coordinates of the image of the ⸢diagonal swap⸣ map on `Fin 2 × Fin 2 →₀ ℚ`. -/
theorem lsum_swap_apply (c : Fin 2 × Fin 2 → ℚ) (F : Fin 2 × Fin 2 →₀ ℚ) (x : Fin 2 × Fin 2) :
    (Finsupp.lsum ℚ fun p : Fin 2 × Fin 2 => c p • Finsupp.lsingle (R := ℚ) (M := ℚ) p.swap) F x =
      c x.swap * F x.swap := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg, mul_add]
  | single p a =>
    by_cases h : p.swap = x
    · subst h
      simp
    · have h' : p ≠ x.swap := fun h' => h (by rw [h', Prod.swap_swap])
      simp [h, h']

/-- The braiding of `Pinned.B`, transported to `Fin 2 × Fin 2 →₀ ℚ`. -/
theorem braiding_eq (t : (Fin 2 →₀ ℚ) ⊗[ℚ] (Fin 2 →₀ ℚ)) :
    finsuppTensorFinsupp' ℚ (Fin 2) (Fin 2) (Pinned.B.braiding t) =
      (Finsupp.lsum ℚ fun p : Fin 2 × Fin 2 =>
        ((Matrix.cartanBraiding Pinned.cartanA2 (fun _ => 1) Pinned.two p.1 p.2 : ℚˣ) : ℚ) •
          Finsupp.lsingle (R := ℚ) (M := ℚ) p.swap) (finsuppTensorFinsupp' ℚ (Fin 2) (Fin 2) t) := by
  simp only [Pinned.B, BraidedVectorSpace.cartanType, BraidedVectorSpace.diagonal,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- The coordinates of `c t`: the `(i, j)` coordinate is `Q j i` times the `(j, i)` coordinate
of `t`. -/
theorem braiding_apply (t : (Fin 2 →₀ ℚ) ⊗[ℚ] (Fin 2 →₀ ℚ)) (i j : Fin 2) :
    finsuppTensorFinsupp' ℚ (Fin 2) (Fin 2) (Pinned.B.braiding t) (i, j) =
      Pinned.q j i * finsuppTensorFinsupp' ℚ (Fin 2) (Fin 2) t (j, i) := by
  rw [braiding_eq, lsum_swap_apply]
  simp only [Prod.swap_prod_mk, cartan_val]

/-- The coordinates of `c (f ⊗ g)`. -/
theorem braiding_tmul_apply (f g : Fin 2 →₀ ℚ) (i j : Fin 2) :
    finsuppTensorFinsupp' ℚ (Fin 2) (Fin 2) (Pinned.B.braiding (f ⊗ₜ[ℚ] g)) (i, j) =
      Pinned.q j i * (f j * g i) := by
  rw [braiding_apply, finsuppTensorFinsupp'_apply_apply]

/-- `c (xᵢ ⊗ xⱼ) = Qᵢⱼ xⱼ ⊗ xᵢ`. -/
theorem braiding_single (i j : Fin 2) :
    Pinned.B.braiding ((Finsupp.single i 1 : Fin 2 →₀ ℚ) ⊗ₜ[ℚ] (Finsupp.single j 1 : Fin 2 →₀ ℚ)) =
      Pinned.q i j • ((Finsupp.single j 1 : Fin 2 →₀ ℚ) ⊗ₜ[ℚ] (Finsupp.single i 1 : Fin 2 →₀ ℚ)) := by
  apply (finsuppTensorFinsupp' ℚ (Fin 2) (Fin 2)).injective
  ext ⟨a, b⟩
  rw [braiding_tmul_apply, map_smul, Finsupp.smul_apply, finsuppTensorFinsupp'_apply_apply]
  simp only [Finsupp.single_apply, smul_eq_mul]
  by_cases h1 : i = b <;> by_cases h2 : j = a <;> simp [h1, h2]

/-- (1) The standard basis is a diagonal basis with matrix `Q`. -/
theorem part1 : ∃ D : Pinned.B.DiagonalBasis (Fin 2),
    (∀ i, D.basis i = Finsupp.single i 1) ∧ D.matrix = Pinned.q := by
  have hb : ∀ i : Fin 2,
      (Finsupp.basisSingleOne : Module.Basis (Fin 2) ℚ (Fin 2 →₀ ℚ)) i = Finsupp.single i 1 :=
    fun i => by rw [Finsupp.coe_basisSingleOne]
  refine ⟨⟨Finsupp.basisSingleOne, Pinned.q, fun i j => ?_⟩, hb, rfl⟩
  rw [hb, hb]
  exact braiding_single i j

/-- (2) The standard basis carries group-type data with `gᵢ (xⱼ) = Qᵢⱼ xⱼ`. -/
theorem part2 : ∃ G : Pinned.B.GroupTypeBasis (Fin 2),
    (∀ i, G.basis i = Finsupp.single i 1) ∧
      ∀ i j, G.g i (Finsupp.single j 1) = Pinned.q i j • Finsupp.single j 1 := by
  have hb : ∀ i : Fin 2,
      (Finsupp.basisSingleOne : Module.Basis (Fin 2) ℚ (Fin 2 →₀ ℚ)) i = Finsupp.single i 1 :=
    fun i => by rw [Finsupp.coe_basisSingleOne]
  have hg : ∀ i j : Fin 2,
      (Finsupp.lsum ℚ fun j : Fin 2 => Pinned.q i j • Finsupp.lsingle (R := ℚ) (M := ℚ) j)
        (Finsupp.single j 1) = Pinned.q i j • (Finsupp.single j 1 : Fin 2 →₀ ℚ) :=
    fun i j => by simp
  refine ⟨⟨Finsupp.basisSingleOne,
    fun i => Finsupp.lsum ℚ fun j : Fin 2 => Pinned.q i j • Finsupp.lsingle (R := ℚ) (M := ℚ) j,
    fun i j => ?_⟩, hb, hg⟩
  rw [hb, hb, braiding_single, hg, TensorProduct.smul_tmul']

theorem q_diag (i : Fin 2) : Pinned.q i i = 4 := by
  fin_cases i <;> simp [Pinned.q]

theorem q_off (i j : Fin 2) (h : i ≠ j) : Pinned.q i j = 1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp_all [Pinned.q]

/-- `4 ∈ ℚ` has infinite order. -/
theorem orderOf_four : orderOf (4 : ℚ) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro n hn h
  have h1 : (1 : ℚ) < 4 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  rw [h] at h1
  exact lt_irrefl _ h1

/-- (3) `Q` is of Cartan type with the Cartan matrix of `A₂`. -/
theorem part3 : Pinned.q.IsCartanTypeWith Pinned.cartanA2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [q_diag]
    norm_num
  · intro i
    fin_cases i <;> simp [Pinned.cartanA2]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Pinned.cartanA2]
  · intro i j _
    left
    rw [q_diag]
    exact orderOf_four
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Pinned.q, Pinned.cartanA2] <;> norm_num

/-- (4) `Q` is indecomposable. -/
theorem part4 : Pinned.q.IsBraidingIndecomposable := by
  intro i j h
  apply SimpleGraph.Adj.reachable
  refine ⟨h, ?_⟩
  rw [q_off i j h, q_off j i h.symm]
  norm_num

theorem fin2_eq_of_ne {a b c : Fin 2} (hab : a ≠ b) (hca : c ≠ a) : c = b := by
  omega

/-- (5) Every diagonal basis of `B` indexed by `Fin 2` has matrix `Q`. -/
theorem part5 (D : Pinned.B.DiagonalBasis (Fin 2)) : D.matrix = Pinned.q := by
  have key : ∀ a b i j : Fin 2,
      Pinned.q j i * (D.basis a j * D.basis b i) =
        D.matrix a b * (D.basis b i * D.basis a j) := by
    intro a b i j
    have h := congrArg (fun t => finsuppTensorFinsupp' ℚ (Fin 2) (Fin 2) t (i, j))
      (D.braiding_tmul a b)
    simpa [braiding_tmul_apply] using h
  have hne : ∀ a, ∃ p, D.basis a p ≠ 0 := by
    intro a
    by_contra hcon
    exact D.basis.ne_zero a (Finsupp.ext fun p => not_not.mp fun hp => hcon ⟨p, hp⟩)
  have hspan : ∀ p, ∃ a, D.basis a p ≠ 0 := by
    intro p
    by_contra hcon
    have hcon' : ∀ a, D.basis a p = 0 := fun a => not_not.mp fun ha => hcon ⟨a, ha⟩
    have h1 := D.basis.sum_repr (Finsupp.single p 1)
    have h2 : (∑ i, (D.basis.repr (Finsupp.single p 1)) i • D.basis i) p = 0 := by
      rw [Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [Finsupp.smul_apply, hcon' i, smul_zero]
    rw [h1, Finsupp.single_eq_same] at h2
    exact one_ne_zero h2
  have hdiag : ∀ a, D.matrix a a = 4 := by
    intro a
    obtain ⟨p, hp⟩ := hne a
    have h := key a a p p
    rw [q_diag] at h
    exact (mul_right_cancel₀ (mul_ne_zero hp hp) h).symm
  have hzero : ∀ a, D.basis a 0 * D.basis a 1 = 0 := by
    intro a
    have h := key a a 0 1
    rw [hdiag a, q_off 1 0 (by decide)] at h
    linarith
  have hoff : ∀ a b, a ≠ b → D.matrix a b = 1 / 2 := by
    intro a b hab
    by_cases h0 : D.basis a 0 = 0
    · obtain ⟨p, hp⟩ := hne a
      have hp1 : p = 1 := by
        fin_cases p
        · exact absurd h0 hp
        · rfl
      subst hp1
      obtain ⟨c, hc⟩ := hspan 0
      have hcb : c = b := fin2_eq_of_ne hab (fun hca => hc (hca ▸ h0))
      subst hcb
      have h := key a c 0 1
      rw [q_off 1 0 (by decide), mul_comm (D.basis c 0)] at h
      exact (mul_right_cancel₀ (mul_ne_zero hp hc) h).symm
    · have h1 : D.basis a 1 = 0 := by
        rcases mul_eq_zero.mp (hzero a) with h | h
        · exact absurd h h0
        · exact h
      obtain ⟨c, hc⟩ := hspan 1
      have hcb : c = b := fin2_eq_of_ne hab (fun hca => hc (hca ▸ h1))
      subst hcb
      have h := key a c 1 0
      rw [q_off 0 1 (by decide), mul_comm (D.basis c 1)] at h
      exact (mul_right_cancel₀ (mul_ne_zero h0 hc) h).symm
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [hdiag, q_diag]
  · rw [hoff a b hab, q_off a b hab]

/-- (6) The all-ones matrix is not of Cartan type. -/
theorem part6 : ¬ (Matrix.of fun _ _ : Fin 2 => (1 : ℚ)).IsCartanType := by
  rintro ⟨a, h⟩
  exact h.diag_ne_one 0 rfl

theorem solution : target :=
  ⟨part1, part2, part3, part4, part5, part6⟩

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for `DiagonalBasis`, read off its proof
term and written out (this is not from the source text). -/
noncomputable def example_DiagonalBasis :=
  Exists.choose (And.left (GivenExample.solution))

/-- The closed term that `GivenExample.solution` above gives for `GroupTypeBasis`, read off its proof
term and written out (this is not from the source text). -/
noncomputable def example_GroupTypeBasis :=
  Exists.choose (And.left (And.right (GivenExample.solution)))

end Given_d3f5de9e

open TensorProduct BraidedVectorSpace

section Helpers

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The braiding `c(x ⊗ y) = g(y) ⊗ x` for an automorphism `g` of `V`. -/
noncomputable def twistFlip (g : V ≃ₗ[k] V) : BraidedVectorSpace k V where
  braiding := TensorProduct.congr (LinearEquiv.refl k V) g ≪≫ₗ TensorProduct.comm k V V
  braid_eq := TensorProduct.ext_threefold fun x y z => by
    simp [braidingOneTwo, braidingTwoThree]

/-- The standard basis of `ι →₀ k` is a diagonal basis of `diagonal q`, with matrix `q`. -/
noncomputable def diagonalBasisOf {ι : Type*} (q : Matrix ι ι kˣ) :
    (diagonal q).DiagonalBasis ι where
  basis := Finsupp.basisSingleOne
  matrix i j := q i j
  braiding_tmul i j := by
    simp [diagonal, finsuppTensorFinsupp'_single_tmul_single,
      finsuppTensorFinsupp'_symm_single_eq_single_one_tmul, Finsupp.smul_single]
    rw [← tmul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Any basis is group-type data for `c(x ⊗ y) = g(y) ⊗ x`, with `g_i = g`. -/
def groupTypeBasisOf {ι : Type*} (g : V ≃ₗ[k] V) (b : Module.Basis ι k V) :
    (twistFlip g).GroupTypeBasis ι where
  basis := b
  g _ := g
  braiding_tmul i j := by simp [twistFlip]

/-- The unit `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- A non-symmetric matrix of nonzero scalars. -/
def qA : Matrix (Fin 2) (Fin 2) ℚˣ := !![two, two ^ 2; two ^ 3, two ^ 4]

/-- The Cartan matrix of type `B_2`. -/
def b2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]

/-- The symmetrizing integers of `B_2`: `d_i a_ij = d_j a_ji`. -/
def d2 : Fin 2 → ℤ := ![1, 2]

end Helpers

/-- The diagonal space of `qA` has the standard basis as a diagonal basis with matrix `qA`
(not `qAᵀ`): `c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i`. -/
theorem diagonal_qA_diagonalBasis :
    ∃ D : (diagonal qA : BraidedVectorSpace ℚ _).DiagonalBasis (Fin 2),
      D.basis = Finsupp.basisSingleOne ∧ D.matrix = fun i j => (qA i j : ℚ) := by
  refine ⟨⟨Finsupp.basisSingleOne, fun i j => qA i j, fun i j => ?_⟩, rfl, rfl⟩
  simp [diagonal, finsuppTensorFinsupp'_single_tmul_single,
    finsuppTensorFinsupp'_symm_single_eq_single_one_tmul, Finsupp.smul_single]
  rw [← tmul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The zero space (`θ = 0`) is of diagonal type. -/
theorem isDiagonalType_zero :
    (twistFlip (LinearEquiv.refl ℚ (Fin 0 →₀ ℚ))).IsDiagonalType :=
  ⟨0, ⟨⟨Finsupp.basisSingleOne, 0, fun i => i.elim0⟩⟩⟩

/-- The empty matrix is indecomposable. -/
theorem isBraidingIndecomposable_empty (q : Matrix (Fin 0) (Fin 0) ℚ) :
    q.IsBraidingIndecomposable :=
  fun i => i.elim0

/-- The path `0 — 1 — 2` is indecomposable although `q_02 q_20 = 1`. -/
theorem isBraidingIndecomposable_path :
    (!![1, 2, 1; 1, 1, 2; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℚ).IsBraidingIndecomposable := by
  have h01 : (!![1, 2, 1; 1, 1, 2; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℚ).braidingGraph.Adj 0 1 :=
    ⟨by decide, by norm_num⟩
  have h12 : (!![1, 2, 1; 1, 1, 2; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℚ).braidingGraph.Adj 1 2 :=
    ⟨by decide, by norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h01.reachable
    | exact h12.reachable
    | exact h01.reachable.symm
    | exact h12.reachable.symm
    | exact h01.reachable.trans h12.reachable
    | exact (h01.reachable.trans h12.reachable).symm

/-- `(1, 2; 1/2, 1)` is decomposable: `q_01 q_10 = 1` although `q_01 ≠ 1`. -/
theorem not_isBraidingIndecomposable :
    ¬ (!![1, 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℚ).IsBraidingIndecomposable := by
  intro h
  have hbot : (!![1, 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℚ).braidingGraph = ⊥ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.braidingGraph]
  have := h 0 1 (by decide)
  rw [hbot, SimpleGraph.reachable_bot] at this
  exact absurd this (by decide)

/-- Every braiding matrix is twist-equivalent to its transpose. -/
theorem isTwistEquivalent_transpose {ι : Type*} (q : Matrix ι ι ℚ) :
    q.IsTwistEquivalent q.transpose :=
  ⟨fun _ => rfl, fun _ _ => mul_comm _ _⟩

/-- `(-1, 1; 1, -1)` and the all-ones matrix have equal products `q_ij q_ji` but differ on the
diagonal: not twist-equivalent. -/
theorem not_isTwistEquivalent_neg_one :
    ¬ (!![-1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℚ).IsTwistEquivalent !![1, 1; 1, 1] := by
  rintro ⟨h, -⟩
  have := h 0
  norm_num at this

/-- The diagonal spaces of `qA` and of its transpose are twist-equivalent. -/
theorem diagonal_qA_isTwistEquivalent_transpose :
    (diagonal qA : BraidedVectorSpace ℚ _).IsTwistEquivalent
      (diagonal qA.transpose : BraidedVectorSpace ℚ _) :=
  ⟨2, diagonalBasisOf qA, diagonalBasisOf qA.transpose, fun _ => rfl, fun _ _ => mul_comm _ _⟩

/-- `1 < x` has infinite order in `ℚ`. -/
theorem orderOf_eq_zero_of_one_lt {x : ℚ} (hx : 1 < x) : orderOf x = 0 :=
  orderOf_eq_zero_iff'.2 fun _ hn => (one_lt_pow₀ hx hn.ne').ne'

/-- The braiding matrix `q^(d_i a_ij)` of `B_2` with `q = 2`, `d = (1, 2)` is of Cartan type with
the Cartan matrix of `B_2` (`q_ii` of infinite order). -/
theorem cartanBraiding_b2_isCartanTypeWith :
    (Matrix.of fun i j => ((b2.cartanBraiding d2 two i j : ℚˣ) : ℚ)).IsCartanTypeWith b2 where
  diag_ne_one i := by fin_cases i <;> norm_num [b2, d2, two]
  diag i := by fin_cases i <;> rfl
  nonpos i j hij := by fin_cases i <;> fin_cases j <;> simp_all [b2]
  neg_lt_orderOf i j _ := by
    left
    fin_cases i <;> exact orderOf_eq_zero_of_one_lt (by norm_num [b2, d2, two])
  mul_eq_zpow i j := by fin_cases i <;> fin_cases j <;> norm_num [b2, d2, two]

/-- The braided vector space of Cartan type of `B_2` (formula (4.1)) is of Cartan type. -/
theorem cartanType_b2_isCartanType :
    ∃ D : (cartanType b2 d2 two : BraidedVectorSpace ℚ _).DiagonalBasis (Fin 2),
      D.matrix.IsCartanType :=
  ⟨diagonalBasisOf _, b2, cartanBraiding_b2_isCartanTypeWith⟩

/-- The all-ones matrix (the flip) is not of Cartan type: `q_ii = 1`. -/
theorem not_isCartanType_one :
    ¬ (Matrix.of fun _ _ => (1 : ℚ) : Matrix (Fin 1) (Fin 1) ℚ).IsCartanType := by
  rintro ⟨a, h⟩
  exact h.diag_ne_one 0 rfl

/-- `q_ii = -1` (order `2`) with `a_01 = a_10 = -2` violates `-a_ij < ord(q_ii)`. -/
theorem not_isCartanTypeWith_neg_one :
    ¬ (!![-1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℚ).IsCartanTypeWith !![2, -2; -2, 2] := by
  intro h
  have := h.neg_lt_orderOf 0 1 (by decide)
  simp [orderOf_neg_one] at this

/-- `(2, 1/4; 1, 2)` is of Cartan type with the affine matrix `A_1^{(1)} = (2, -2; -2, 2)` only,
whose determinant is `0`: not of finite Cartan type. -/
theorem not_isFiniteCartanType_affine :
    ¬ (!![2, 1 / 4; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ).IsFiniteCartanType := by
  rintro ⟨a, h, hpos⟩
  have key : ∀ i j : Fin 2, i ≠ j → a i j = -2 := by
    intro i j hij
    have h1 := h.mul_eq_zpow i j
    refine zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num) ?_
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num [← h1]
  have hdet := hpos Finset.univ
  let e := Equiv.subtypeUnivEquiv (p := (· ∈ (Finset.univ : Finset (Fin 2)))) Finset.mem_univ
  change 0 < (a.submatrix e e).det at hdet
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fin_two, h.diag 0, h.diag 1, key 0 1 (by decide),
    key 1 0 (by decide)] at hdet
  norm_num at hdet

/-- The braiding on the zero space is of finite Cartan type (the empty Cartan matrix). -/
theorem isFiniteCartanType_empty (q : Matrix (Fin 0) (Fin 0) ℚ) : q.IsFiniteCartanType :=
  ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun _ => by rw [Matrix.det_isEmpty]; exact one_pos⟩

/-- The flip of `ℚ²` is of group type (`g_i = id`). -/
theorem isGroupType_flip : (twistFlip (LinearEquiv.refl ℚ (ℚ × ℚ))).IsGroupType :=
  ⟨2, ⟨⟨Module.Basis.finTwoProd ℚ, fun _ => LinearMap.id, fun i j => by simp [twistFlip]⟩⟩⟩

/-- The zero space (`θ = 0`) is of group type. -/
theorem isGroupType_zero : (twistFlip (LinearEquiv.refl ℚ (Fin 0 →₀ ℚ))).IsGroupType :=
  ⟨0, ⟨groupTypeBasisOf _ Finsupp.basisSingleOne⟩⟩

/-- The flip of `ℚ²` is of finite group type: the `g_i` generate the trivial group. -/
theorem isFiniteGroupType_flip : (twistFlip (LinearEquiv.refl ℚ (ℚ × ℚ))).IsFiniteGroupType := by
  refine ⟨2, groupTypeBasisOf _ (Module.Basis.finTwoProd ℚ), fun _ => 1, fun _ => rfl, ?_⟩
  rw [show Subgroup.closure (Set.range fun _ : Fin 2 =>
      (1 : LinearMap.GeneralLinearGroup ℚ (ℚ × ℚ))) = ⊥ from
    (Subgroup.closure_eq_bot_iff).2 (by rintro _ ⟨_, rfl⟩; rfl)]
  infer_instance

/-- Every `c(x ⊗ y) = g(y) ⊗ x` (with any basis) is of abelian group type, also when `g` is not
diagonalizable. -/
theorem isAbelianGroupType_twistFlip {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {θ : ℕ} (g : V ≃ₗ[k] V) (b : Module.Basis (Fin θ) k V) :
    (twistFlip g).IsAbelianGroupType :=
  ⟨θ, groupTypeBasisOf g b, fun _ => LinearMap.GeneralLinearGroup.ofLinearEquiv g,
    fun _ => rfl, Subgroup.isMulCommutative_closure (by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; rfl)⟩

/-- `c(x ⊗ y) = 2y ⊗ x` on the line `ℚ` is not of finite group type: `g_1 = 2` has infinite
order, whatever the basis. -/
theorem not_isFiniteGroupType_two :
    ¬ (twistFlip (LinearEquiv.smulOfUnit two : ℚ ≃ₗ[ℚ] ℚ)).IsFiniteGroupType := by
  rintro ⟨θ, D, u, hu, hfin⟩
  obtain ⟨i⟩ := D.basis.index_nonempty
  have hx : D.basis i ≠ 0 := D.basis.ne_zero i
  have hgx : D.g i (D.basis i) = 2 * D.basis i := by
    have h := congrArg (TensorProduct.lid ℚ ℚ) (D.braiding_tmul i i)
    simp [twistFlip, LinearEquiv.smulOfUnit, two, Units.smul_def] at h
    exact (h.resolve_right hx).symm
  have hg : D.g i = (2 : ℚ) • 1 := by
    refine LinearMap.ext_ring ?_
    have : (1 : ℚ) = (D.basis i)⁻¹ • D.basis i := by simp [hx]
    rw [this, map_smul, hgx, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hx, mul_one]
    simp [hx]
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1
    (isOfFinOrder_of_finite (⟨u i, Subgroup.subset_closure ⟨i, rfl⟩⟩ :
      Subgroup.closure (Set.range u)))
  have h1 := congrArg (fun z : Subgroup.closure (Set.range u) =>
    ((z : LinearMap.GeneralLinearGroup ℚ ℚ) : Module.End ℚ ℚ) 1) hpow
  simp only [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val, hu, hg, smul_pow, one_pow,
    OneMemClass.coe_one, Units.val_one] at h1
  simp at h1
  exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne').ne' h1

