import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.Lemmas.QuantumGroup.Corep.CommutativeTensor
import Canon.Lemmas.QuantumGroup.Corep.LinearNotMonoidal
import Canon.Lemmas.QuantumGroup.Corep.SUqIrreducible
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.ConverseCorep
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.FusionCorep
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.InvariantVector
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.MonoidalEquivalence
import Canon.QuantumGroup.CompactMatrix.Witnesses.FiniteGroups
import Canon.QuantumGroup.Corepresentation
import Canon.QuantumGroup.FreeOrthogonal
import Canon.QuantumGroup.SUq

/-!
# Tests of finite-dimensional unitary corepresentations and monoidal equivalence
-/

noncomputable section

namespace CorepresentationSanity

open CategoryTheory MonoidalCategory Matrix CompactMatrixQuantumGroup
open CompactMatrixQuantumGroup.Witnesses UnitaryCorep
open scoped TensorProduct

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{0} n}

/-- The trivial corepresentation is one-dimensional, with coefficient `1`. -/
theorem trivial_spec :
    (UnitaryCorep.trivial G).dim = 1 ∧ ∀ i j, (UnitaryCorep.trivial G).mat i j = 1 :=
  ⟨rfl, fun i j => (congrArg (fun x : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) G.carrier) x j)
    (Subsingleton.elim (α := Fin 1) i j)).trans (Matrix.one_apply_eq (j : Fin 1))⟩

/-- The index type of the trivial corepresentation has one element. -/
theorem subsingleton_trivial : Subsingleton (Fin (UnitaryCorep.trivial G).dim) :=
  inferInstanceAs (Subsingleton (Fin 1))

/-- The index type of the fundamental corepresentation of the group with two elements has one
element. -/
theorem subsingleton_fundamental : Subsingleton (Fin (fundamental signGroup).dim) :=
  inferInstanceAs (Subsingleton (Fin 1))

/-- The fundamental corepresentation has the fundamental matrix as coefficients. -/
theorem fundamental_spec :
    (fundamental G).dim = n ∧ ∀ i j : Fin n, (fundamental G).mat i j = G.fund i j :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The entries of a tensor product, in this order of the factors. -/
theorem tensor_spec (V W : UnitaryCorep G) : (V.tensor W).dim = V.dim * W.dim ∧
    ∀ (i : Fin V.dim) (k : Fin W.dim) (j : Fin V.dim) (l : Fin W.dim),
      (V.tensor W).mat (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
        V.mat i j * W.mat k l :=
  ⟨rfl, fun i k j l => finKron_apply _ _ i k j l⟩

/-- The diagonal blocks of a direct sum are the summands and the others are zero. -/
theorem directSum_spec {N : ℕ} (V : Fin N → UnitaryCorep G) :
    (directSum V).dim = ∑ i, (V i).dim ∧
      (∀ (i : Fin N) (k l : Fin (V i).dim),
        (directSum V).mat (finSigmaFinEquiv ⟨i, k⟩) (finSigmaFinEquiv ⟨i, l⟩) = (V i).mat k l) ∧
      ∀ (i j : Fin N) (k : Fin (V i).dim) (l : Fin (V j).dim), i ≠ j →
        (directSum V).mat (finSigmaFinEquiv ⟨i, k⟩) (finSigmaFinEquiv ⟨j, l⟩) = 0 := by
  refine ⟨rfl, fun i k l => ?_, fun i j k l h => ?_⟩
  · simp [directSum]
  · simp [directSum, Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- A direct sum with one summand is that summand. -/
theorem directSum_single (V : UnitaryCorep G) :
    Nonempty (directSum (fun _ : Fin 1 => V) ≅ V) := by
  refine ⟨castIso (Fin.sum_univ_one fun _ : Fin 1 => V.dim) (Matrix.ext fun (p q : Fin (∑ _i : Fin 1, V.dim)) => ?_)⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective p
  obtain ⟨⟨j, l⟩, rfl⟩ := finSigmaFinEquiv.surjective q
  obtain rfl := Subsingleton.elim i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  refine ((directSum_spec fun _ : Fin 1 => V).2.1 0 k l).trans ?_
  have hval : ∀ x : Fin V.dim,
      (finSigmaFinEquiv (n := fun _ : Fin 1 => V.dim) ⟨0, x⟩ : ℕ) = x := fun x => by
    simp [finSigmaFinEquiv_apply]
  exact congrArg₂ V.mat (Fin.ext (hval k).symm) (Fin.ext (hval l).symm)

/-- The first block of a direct sum is its first summand. -/
theorem directSum_first {N : ℕ} (V : Fin (N + 1) → UnitaryCorep G) (k l : Fin (V 0).dim)
    (p q : Fin (directSum V).dim) (hp : (p : ℕ) = k) (hq : (q : ℕ) = l) :
    (directSum V).mat p q = (V 0).mat k l := by
  have e : ∀ (k : Fin (V 0).dim) (p : Fin (directSum V).dim), (p : ℕ) = k →
      p = finSigmaFinEquiv ⟨0, k⟩ := fun k p hp => Fin.ext (by simp [finSigmaFinEquiv_apply, hp])
  rw [e k p hp, e l q hq]
  exact (directSum_spec V).2.1 0 k l

/-- The coefficients of the fundamental corepresentation generate the C*-algebra. -/
theorem fundamental_generates :
    Dense ((StarAlgebra.adjoin ℂ (Set.range fun x : Fin (fundamental G).dim × Fin (fundamental G).dim =>
      (fundamental G).mat x.1 x.2) : StarSubalgebra ℂ G.carrier) : Set G.carrier) :=
  G.dense_adjoin

/-- The intertwiners are the matrices `T` with `T v = w T`, entry by entry. -/
theorem intertwiners_iff (V W : UnitaryCorep G) (T : Matrix (Fin W.dim) (Fin V.dim) ℂ) :
    T ∈ intertwiners V W ↔
      ∀ i j, ∑ k, T i k • V.mat k j = ∑ k, T k j • W.mat i k := by
  rw [mem_intertwiners, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [Matrix.mul_apply, scalarMat, Matrix.map_apply, Algebra.smul_def,
    Algebra.commutes (T _ j)]

/-- One-dimensional corepresentations with different coefficients have no intertwiner but zero. -/
theorem intertwiners_eq_zero_of_ne (V W : UnitaryCorep G) (i : Fin V.dim) (j : Fin W.dim)
    (hV : V.dim = 1) (hW : W.dim = 1) (hne : V.mat i i ≠ W.mat j j)
    (T : Matrix (Fin W.dim) (Fin V.dim) ℂ) (hT : T ∈ intertwiners V W) : T = 0 := by
  have : Subsingleton (Fin V.dim) := hV ▸ inferInstance
  have : Subsingleton (Fin W.dim) := hW ▸ inferInstance
  refine Matrix.ext fun b a => ?_
  obtain rfl := Subsingleton.elim a i
  obtain rfl := Subsingleton.elim b j
  have h := (intertwiners_iff V W T).1 hT b a
  rw [Fintype.sum_subsingleton _ a, Fintype.sum_subsingleton _ b, ← sub_eq_zero, ← smul_sub,
    smul_eq_zero] at h
  exact h.resolve_right (sub_ne_zero.2 hne)

/-- The trivial corepresentation is a left unit for the tensor product. -/
theorem trivial_tensor (V : UnitaryCorep G) :
    Nonempty ((UnitaryCorep.trivial G).tensor V ≅ V) :=
  ⟨castIso (one_mul V.dim) (one_finKron _)⟩

/-- A one-dimensional corepresentation is irreducible. -/
theorem isIrreducible_of_dim_one (V : UnitaryCorep G) (h : V.dim = 1) : V.IsIrreducible := by
  have : Subsingleton (Fin V.dim) := h ▸ inferInstance
  refine ⟨h ▸ one_ne_zero, fun f => ?_⟩
  refine ⟨Hom.matrix f ⟨0, h ▸ one_pos⟩ ⟨0, h ▸ one_pos⟩, hom_ext ?_⟩
  ext i j
  rw [matrix_smul, matrix_id, Matrix.smul_apply, Subsingleton.elim i ⟨0, h ▸ one_pos⟩,
    Subsingleton.elim j ⟨0, h ▸ one_pos⟩, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- The zero corepresentation is not irreducible. -/
theorem not_isIrreducible_zero :
    ¬(directSum (fun _ : Fin 0 => (UnitaryCorep.trivial G : UnitaryCorep G))).IsIrreducible :=
  fun h => h.1 rfl

/-- The trivial and the nontrivial corepresentation of the group with two elements have no common
intertwiner, and their sum is not irreducible. -/
theorem signGroup_intertwiners (T : Matrix (Fin (fundamental signGroup).dim)
    (Fin (UnitaryCorep.trivial signGroup).dim) ℂ)
    (hT : T ∈ intertwiners (UnitaryCorep.trivial signGroup) (fundamental signGroup)) : T = 0 := by
  refine Matrix.ext fun i j => ?_
  have := subsingleton_trivial (G := signGroup)
  have := subsingleton_fundamental
  have h := (intertwiners_iff _ _ T).1 hT i j
  rw [Fintype.sum_subsingleton _ j, Fintype.sum_subsingleton _ i,
    (trivial_spec (G := signGroup)).2] at h
  have h2 : T i j * 1 = T i j * -1 := congrArg Prod.snd h
  simpa [eq_neg_iff_add_eq_zero, ← two_mul] using h2

/-- Tensor squares: the nontrivial character of the group with two elements squares to `1`, with
the identity as intertwiner. -/
theorem signGroup_tensor_sq :
    Nonempty ((fundamental signGroup).tensor (fundamental signGroup) ≅
      UnitaryCorep.trivial signGroup) := by
  refine ⟨castIso rfl (finKron_ext fun i k j l => ?_)⟩
  exact ((tensor_spec (fundamental signGroup) (fundamental signGroup)).2 i k j l).trans
    (sign_mul_self.trans ((trivial_spec (G := signGroup)).2 _ _).symm)

/-- A reducible corepresentation: `1 ⊕ 1`. -/
theorem not_isIrreducible_two :
    ¬(directSum (fun _ : Fin 2 => (UnitaryCorep.trivial G : UnitaryCorep G))).IsIrreducible := by
  intro h
  have hone : (directSum (fun _ : Fin 2 => (UnitaryCorep.trivial G : UnitaryCorep G))).mat = 1 := by
    refine Matrix.ext fun (p q : Fin (∑ _i : Fin 2, 1)) => ?_
    obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    obtain ⟨⟨j, l⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    rcases eq_or_ne i j with rfl | hij
    · refine ((directSum_spec fun _ : Fin 2 => UnitaryCorep.trivial G).2.1 i k l).trans ?_
      obtain rfl : k = l := Subsingleton.elim k l
      exact ((trivial_spec (G := G)).2 k k).trans
        (Matrix.one_apply_eq (finSigmaFinEquiv (n := fun _ : Fin 2 => 1) ⟨i, k⟩)).symm
    · refine ((directSum_spec fun _ : Fin 2 => UnitaryCorep.trivial G).2.2 i j k l hij).trans ?_
      exact (Matrix.one_apply_ne fun e =>
        hij (congrArg Sigma.fst (finSigmaFinEquiv.injective e))).symm
  set V := directSum (fun _ : Fin 2 => (UnitaryCorep.trivial G : UnitaryCorep G))
  let p : Fin V.dim := finSigmaFinEquiv (n := fun _ : Fin 2 => 1) ⟨0, 0⟩
  let q : Fin V.dim := finSigmaFinEquiv (n := fun _ : Fin 2 => 1) ⟨1, 0⟩
  have hpq : p ≠ q := fun e =>
    absurd (congrArg Sigma.fst (finSigmaFinEquiv.injective e)) (by decide)
  obtain ⟨c, hc⟩ := h.2 (homMk (Matrix.single p q 1) (by rw [mem_intertwiners, hone, mul_one, one_mul]))
  have h1 := congrFun (congrFun (congrArg Hom.matrix hc) p) q
  rw [matrix_homMk, matrix_smul, matrix_id, Matrix.smul_apply, Matrix.one_apply_ne hpq,
    smul_zero, Matrix.single_apply_same] at h1
  exact one_ne_zero h1

/-- In a matrix `u` with `u F = F ū` and `u u* = 1` the products of two entries contract with `F`
to scalars, the product being taken in this order. -/
theorem sum_smul_mul_entries {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] {m : ℕ}
    (F : Matrix (Fin m) (Fin m) ℂ) (u : Matrix (Fin m) (Fin m) A)
    (hF : u * F.map (algebraMap ℂ A) = F.map (algebraMap ℂ A) * u.map star) (hu : u * star u = 1)
    (a b : Fin m) : ∑ c, ∑ d, F d c • (u a c * u b d) = F b a • (1 : A) := by
  have h1 : ∀ c d, F d c • (u a c * u b d) = u a c * (u b d * F.map (algebraMap ℂ A) d c) := by
    intro c d
    rw [Algebra.smul_def, Algebra.commutes, mul_assoc, Matrix.map_apply]
  simp only [h1, ← Finset.mul_sum, ← Matrix.mul_apply, hF]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ d, ∑ c, u a c * star (u d c) = (1 : Matrix (Fin m) (Fin m) A) a d := fun d => by
    rw [← hu, Matrix.mul_apply]; rfl
  calc ∑ d, ∑ c, u a c * (F.map (algebraMap ℂ A) b d * u.map star d c)
      = ∑ d, F.map (algebraMap ℂ A) b d * ∑ c, u a c * star (u d c) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.map_apply, ← mul_assoc, ← mul_assoc, Algebra.commutes, Matrix.map_apply]
    _ = F b a • (1 : A) := by
        simp only [h2, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, Matrix.map_apply, Algebra.algebraMap_eq_smul_one]

/-- The vector `∑ i, e_i ⊗ F e_i` intertwines the trivial corepresentation and `u ⊗ u`. -/
theorem cup_mem_intertwiners {m : ℕ} (F : GL (Fin m) ℂ)
    (T : Matrix (Fin ((fundamental (freeOrthogonal F)).tensor (fundamental (freeOrthogonal F))).dim)
      (Fin (UnitaryCorep.trivial (freeOrthogonal F)).dim) ℂ)
    (hT : ∀ (a b : Fin m) j, T (finProdFinEquiv (a, b)) j = (F : Matrix (Fin m) (Fin m) ℂ) b a) :
    T ∈ intertwiners (UnitaryCorep.trivial (freeOrthogonal F))
      ((fundamental (freeOrthogonal F)).tensor (fundamental (freeOrthogonal F))) := by
  refine (intertwiners_iff _ _ T).2 fun p j => ?_
  have := subsingleton_trivial (G := freeOrthogonal F)
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := m) (n := m)).surjective p
  rw [Fintype.sum_subsingleton _ j,
    (trivial_spec (G := freeOrthogonal F)).2]
  refine (congrArg (· • (1 : (freeOrthogonal F).carrier)) (hT a b j)).trans (Eq.trans ?_
    ((Fintype.sum_prod_type _).symm.trans (Equiv.sum_comp (finProdFinEquiv (m := m) (n := m)) _)).symm.symm)
  refine ((sum_smul_mul_entries (A := (freeOrthogonal F).carrier)
    (F : Matrix (Fin m) (Fin m) ℂ) (freeOrthogonal F).fund
    (FreeOrthogonal.fundMatrix_spec F).2 (Unitary.mem_iff.1 (freeOrthogonal F).fund_mem_unitary).2
    a b).symm).trans ?_
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    congrArg₂ (· • ·) (hT c d j).symm
      ((tensor_spec (fundamental (freeOrthogonal F)) (fundamental (freeOrthogonal F))).2 a b c d).symm

/-- Monoidal equivalence is reflexive. -/
theorem isMonoidallyEquivalent_refl : IsMonoidallyEquivalent G G := by
  refine ⟨𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance, fun _ _ _ => rfl,
    fun V W => ?_, ?_⟩
  · exact hom_ext Matrix.conjTranspose_one
  · exact hom_ext Matrix.conjTranspose_one

/-- A compact matrix quantum group with no functions but the scalars has only trivial
corepresentations. -/
theorem mat_eq_one_of_scalar (W : UnitaryCorep G)
    (hG : ∀ a : G.carrier, ∃ c : ℂ, a = algebraMap ℂ G.carrier c) : W.mat = 1 := by
  choose C hC using fun i j => hG (W.mat i j)
  have hsq : W.mat * W.mat = W.mat := by
    refine Matrix.ext fun i j => ?_
    have h : algebraMap ℂ (CStarMinTensor G.carrier G.carrier) (C i j) =
        algebraMap ℂ (CStarMinTensor G.carrier G.carrier) (∑ k, C i k * C k j) := by
      rw [← AlgHomClass.commutes G.comul, ← hC, W.comul_mat, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hC i k, hC k j, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        CStarMinTensor.smul_tmul, CStarMinTensor.tmul_smul, CStarMinTensor.tmul_one_one,
        smul_smul, ← Algebra.algebraMap_eq_smul_one]
    have : Nontrivial (G.carrier ⊗[ℂ] G.carrier) := ⟨1, 0, fun e => one_ne_zero (α := G.carrier)
      (by simpa [Algebra.TensorProduct.one_def] using congrArg (LinearMap.mul' ℂ G.carrier) e)⟩
    have : Nontrivial (CStarMinTensor G.carrier G.carrier) :=
      (CStarMinTensor.ofAlgTensor_injective (A := G.carrier) (B := G.carrier)).nontrivial
    rw [Matrix.mul_apply, hC i j, (algebraMap ℂ _).injective h, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hC i k, hC k j, map_mul]
  have hu := (Unitary.mem_iff.1 W.mat_mem_unitary).1
  calc W.mat = star W.mat * W.mat * W.mat := by rw [hu, one_mul]
    _ = 1 := by rw [mul_assoc, hsq, hu]

/-- A corepresentation of the trivial group is the identity matrix. -/
theorem trivialGroup_mat (W : UnitaryCorep trivialGroup) : W.mat = 1 :=
  mat_eq_one_of_scalar W fun a => ⟨a, rfl⟩

/-- The irreducible corepresentations of `O⁺(F)` and their fusion rule. -/
theorem exists_fusion {m : ℕ} (hm : 2 ≤ m) {F : GL (Fin m) ℂ} {c : ℝ}
    (hF : IsAdmissibleParameter F c) :
    ∃ u : ℕ → UnitaryCorep (freeOrthogonal F),
      (∀ k, (u k).IsIrreducible) ∧
      (∀ k l, k ≠ l → IsEmpty (u k ≅ u l)) ∧
      (∀ v : UnitaryCorep (freeOrthogonal F), v.IsIrreducible → ∃ k, Nonempty (v ≅ u k)) ∧
      u 0 = UnitaryCorep.trivial (freeOrthogonal F) ∧
      u 1 = fundamental (freeOrthogonal F) ∧
      ∀ k l, Nonempty ((u k).tensor (u l) ≅
        directSum fun j : Fin (min k l + 1) => u (k + l - 2 * (j : ℕ))) := by
  have : NeZero m := ⟨by omega⟩
  have hc := FreeOrth.ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).mp F.isUnit) hF
  obtain ⟨z, hz, hD⟩ := FreeOrth.CupData.exists_ofAdmissible_mat
    (F : Matrix (Fin m) (Fin m) ℂ) c hc hF
  exact FreeOrth.exists_fusion_rules hm (FreeOrth.isTLModel_freeOrthogonal hc hz hF hD)
    fun v => FreeOrth.isGenerated_wordPow_freeOrthogonal hc hz hF hD v.mat_mem_unitary v.comul_mat

/-- The fundamental corepresentation of `O⁺(F)` is irreducible, of dimension `m ≥ 2`. -/
theorem isIrreducible_fundamental {m : ℕ} (hm : 2 ≤ m) {F : GL (Fin m) ℂ} {c : ℝ}
    (hF : IsAdmissibleParameter F c) :
    (fundamental (freeOrthogonal F)).dim = m ∧ (fundamental (freeOrthogonal F)).IsIrreducible := by
  obtain ⟨u, hirr, -, -, -, hone, -⟩ := exists_fusion hm hF
  exact ⟨rfl, hone ▸ hirr 1⟩

/-- A sum of two nonzero corepresentations is reducible. -/
theorem not_isIrreducible_sum (V : Fin 2 → UnitaryCorep G) (h : ∀ i, (V i).dim ≠ 0) :
    ¬(directSum V).IsIrreducible := by
  intro hirr
  let p : Fin (directSum V).dim :=
    finSigmaFinEquiv ⟨0, ⟨0, Nat.pos_of_ne_zero (h 0)⟩⟩
  let q : Fin (directSum V).dim :=
    finSigmaFinEquiv ⟨1, ⟨0, Nat.pos_of_ne_zero (h 1)⟩⟩
  let d : Fin (directSum V).dim → ℂ := fun r =>
    if (finSigmaFinEquiv.symm r : Σ i : Fin 2, Fin (V i).dim).1 = 0 then 1 else 0
  have hT : Matrix.diagonal d ∈ intertwiners (directSum V) (directSum V) := by
    rw [mem_intertwiners]
    refine Matrix.ext fun r t => ?_
    rw [scalarMat, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul, Matrix.mul_diagonal]
    obtain ⟨⟨i, k⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => (V i).dim)).surjective r
    obtain ⟨⟨j, l⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => (V i).dim)).surjective t
    rcases eq_or_ne i j with rfl | hij
    · simp only [d, Equiv.symm_apply_apply]
      exact Algebra.commutes _ _
    · rw [(directSum_spec V).2.2 i j k l hij, mul_zero, zero_mul]
  obtain ⟨c, hc⟩ := hirr.2 (homMk (Matrix.diagonal d) hT)
  have hp := congrFun (congrFun (congrArg Hom.matrix hc) p) p
  have hq := congrFun (congrFun (congrArg Hom.matrix hc) q) q
  rw [matrix_homMk, matrix_smul, matrix_id, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.diagonal_apply_eq] at hp hq
  simp [d, p, q] at hp hq
  exact one_ne_zero (hp.trans hq.symm)

/-- Monoidal equivalence is transitive. -/
theorem isMonoidallyEquivalent_trans {m k : ℕ} {H : CompactMatrixQuantumGroup.{0} m}
    {K : CompactMatrixQuantumGroup.{0} k} (h₁ : IsMonoidallyEquivalent G H)
    (h₂ : IsMonoidallyEquivalent H K) : IsMonoidallyEquivalent G K := by
  obtain ⟨F, _, _, _, _, hd₁, hμ₁, hε₁⟩ := h₁
  obtain ⟨F', _, _, _, _, hd₂, hμ₂, hε₂⟩ := h₂
  refine ⟨F ⋙ F', inferInstance, inferInstance, inferInstance, inferInstance, fun X Y f => ?_,
    fun X Y => ?_, ?_⟩
  · rw [Functor.comp_map, hd₁, hd₂, Functor.comp_map]
  · rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ,
      TensorCat.DaggerCategory.dagger_comp, ← hd₂, hμ₁, hμ₂]
  · rw [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η,
      TensorCat.DaggerCategory.dagger_comp, ← hd₂, hε₁, hε₂]

/-- An example of Bichon, De Rijdt and Vaes: the free orthogonal quantum group of size three is
monoidally equivalent to some `SU_q(2)`, although their fundamental matrices have different
sizes. -/
theorem exists_equivalent_size_three :
    ∃ (q : ℝ) (hq : q ≠ 0),
      IsMonoidallyEquivalent (freeOrthogonal (1 : GL (Fin 3) ℂ)) (SUq q hq) := by
  have : NeZero 3 := ⟨by norm_num⟩
  have hF : IsAdmissibleParameter (1 : GL (Fin 3) ℂ) 1 := by
    simp [IsAdmissibleParameter]
  obtain ⟨q, hq, -⟩ := FreeOrth.existsUnique_qParameter (by norm_num) one_ne_zero hF
  exact ⟨q, hq.2.1, FreeOrth.isMonoidallyEquivalent_SUq (by norm_num) hF hq⟩

/-- The orthogonal quantum groups of sizes two and three, though their irreducible
corepresentations are both numbered by `ℕ`, are not monoidally equivalent. -/
theorem not_isMonoidallyEquivalent_two_three :
    ¬IsMonoidallyEquivalent (freeOrthogonal (1 : GL (Fin 2) ℂ))
      (freeOrthogonal (1 : GL (Fin 3) ℂ)) := by
  intro h
  have hF : ∀ {k : ℕ}, IsAdmissibleParameter (1 : GL (Fin k) ℂ) 1 := by
    simp [IsAdmissibleParameter]
  obtain ⟨u₁, hirr₁, hne₁, -, -, hone₁, hfus₁⟩ := exists_fusion (le_refl 2) hF
  obtain ⟨u₂, hirr₂, hne₂, hall₂, hzero₂, hone₂, hfus₂⟩ :=
    exists_fusion (m := 3) (by norm_num) hF
  have e := FreeOrth.trace_div_eq_of_isMonoidallyEquivalent (le_refl 2) (by norm_num)
    (1 : GL (Fin 2) ℂ) (1 : GL (Fin 3) ℂ) 1 1 hF hF hirr₁ hne₁ hone₁ hfus₁ hirr₂ hne₂ hall₂
    hzero₂ hone₂ hfus₂ h
  simp at e

/-- The trivial group and the group with two elements are not monoidally equivalent: the first has
one irreducible corepresentation up to equivalence. -/
theorem not_isMonoidallyEquivalent : ¬IsMonoidallyEquivalent signGroup trivialGroup := by
  rintro ⟨F, _, _, _, _, -⟩
  have hdim : ∀ V : UnitaryCorep signGroup, V.dim = 1 → (F.obj V).dim = 1 := by
    intro V hV
    obtain ⟨-, hs⟩ := isIrreducible_of_dim_one V hV
    have hone : (F.obj V).mat = 1 → ∀ p q : Fin (F.obj V).dim, p = q := by
      intro hm p q
      by_contra hpq
      obtain ⟨g, hg⟩ := F.map_surjective
        (homMk (V := F.obj V) (W := F.obj V) (Matrix.single p q 1) (by rw [mem_intertwiners, hm, mul_one, one_mul]))
      obtain ⟨c, rfl⟩ := hs g
      rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hg
      have h1 := congrFun (congrFun (congrArg Hom.matrix hg) p) q
      rw [matrix_homMk, matrix_smul, matrix_id, Matrix.smul_apply, Matrix.one_apply_ne hpq,
        smul_zero, Matrix.single_apply_same] at h1
      exact zero_ne_one h1
    have hmat : (F.obj V).mat = 1 := trivialGroup_mat _
    have hle : (F.obj V).dim ≤ 1 := by
      by_contra hlt
      exact absurd (hone hmat ⟨0, by omega⟩ ⟨1, by omega⟩) (by simp)
    refine le_antisymm hle (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    have h00 : (𝟙 (F.obj V)) = 0 := hom_ext (by
      ext p
      exact absurd p.2 (by omega))
    have : (𝟙 V) = 0 := F.map_injective (by rw [F.map_id, F.map_zero, h00])
    have h1 := congrFun (congrFun (congrArg Hom.matrix this) ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at h1
  have hiso : Nonempty (F.obj (UnitaryCorep.trivial signGroup) ≅ F.obj (fundamental signGroup)) := by
    refine ⟨castIso ((hdim _ rfl).trans (hdim (fundamental signGroup) rfl).symm) ?_⟩
    rw [trivialGroup_mat, trivialGroup_mat]
    exact (Matrix.submatrix_one _ (Fin.cast_injective _)).symm
  obtain ⟨e⟩ := hiso
  have h0 := signGroup_intertwiners _ (F.preimageIso e).hom.2
  have h1 := congrArg (fun f => Hom.matrix f) (F.preimageIso e).hom_inv_id
  simp only [matrix_comp, matrix_id] at h1
  rw [show Hom.matrix (F.preimageIso e).hom = 0 from h0, Matrix.mul_zero] at h1
  exact zero_ne_one (congrFun (congrFun h1 (0 : Fin 1)) (0 : Fin 1))

/-- Not every two compact matrix quantum groups are monoidally equivalent. -/
theorem not_forall_isMonoidallyEquivalent :
    ¬ ∀ G H : CompactMatrixQuantumGroup.{0} 1, IsMonoidallyEquivalent G H :=
  fun h => not_isMonoidallyEquivalent (h _ _)

/-- Monoidal equivalence asks for essential surjectivity: the trivial group is not monoidally
equivalent to the group with two elements, whose nontrivial character is not in the image. -/
theorem not_isMonoidallyEquivalent_trivial_sign :
    ¬IsMonoidallyEquivalent trivialGroup signGroup := by
  rintro ⟨F, hF, _, _, hE, -⟩
  obtain ⟨V, ⟨e⟩⟩ : ∃ V, Nonempty (F.obj V ≅ fundamental signGroup) :=
    ⟨_, ⟨F.objObjPreimageIso (fundamental signGroup)⟩⟩
  have hdim : V.dim = 1 := by
    refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    · by_contra hlt
      let g : V ⟶ V := homMk (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1)
        (by rw [mem_intertwiners, trivialGroup_mat, mul_one, one_mul])
      obtain ⟨c, hc⟩ := (isIrreducible_of_dim_one (fundamental signGroup) rfl).2
        (e.inv ≫ F.map g ≫ e.hom)
      have hg : g = c • 𝟙 V := F.map_injective (by
        rw [F.map_smul, F.map_id]
        rw [← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc, hc]
        simp)
      have h1 := congrFun (congrFun (congrArg Hom.matrix hg) ⟨0, by omega⟩) ⟨1, by omega⟩
      simp [g, matrix_homMk] at h1
    · have h00 : 𝟙 V = 0 := hom_ext (Matrix.ext fun p => absurd p.2 (by omega))
      have h01 : 𝟙 (fundamental signGroup) = 0 := by
        rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← F.map_id, h00, F.map_zero]
        simp
      exact one_ne_zero (congrFun (congrFun (congrArg Hom.matrix h01) (0 : Fin 1)) (0 : Fin 1))
  let u : 𝟙_ (UnitaryCorep trivialGroup) ≅ V := castIso hdim.symm (by
    rw [trivialGroup_mat V, trivialGroup_mat]
    exact (Matrix.submatrix_one _ (Fin.cast_injective _)).symm)
  let i := Functor.Monoidal.εIso F ≪≫ F.mapIso u ≪≫ e
  have h0 := signGroup_intertwiners _ i.hom.2
  have h1 := congrArg (fun f => Hom.matrix f) i.hom_inv_id
  simp only [matrix_comp, matrix_id] at h1
  rw [show Hom.matrix i.hom = 0 from h0, Matrix.mul_zero] at h1
  exact zero_ne_one (congrFun (congrFun h1 (0 : Fin 1)) (0 : Fin 1))

/-- Nor is a quantum group with no functions but the scalars monoidally equivalent to every
other: a fully faithful tensor functor into the corepresentations is not enough. -/
theorem not_forall_isMonoidallyEquivalent_of_scalar :
    ¬ ∀ G H : CompactMatrixQuantumGroup.{0} 1,
      (∀ a : G.carrier, ∃ c : ℂ, a = algebraMap ℂ G.carrier c) → IsMonoidallyEquivalent G H :=
  fun h => not_isMonoidallyEquivalent_trivial_sign (h _ _ fun a => ⟨a, rfl⟩)

/-- The form of the definition with intertwiners: a monoidal equivalence gives a bijection of the
classes of irreducible corepresentations, fixing the trivial one, with linear bijections of the
intertwiner spaces between tensor products. -/
theorem exists_bijection_of_isMonoidallyEquivalent {m : ℕ} {H : CompactMatrixQuantumGroup.{0} m}
    (h : IsMonoidallyEquivalent G H) :
    ∃ φ : UnitaryCorep G → UnitaryCorep H,
      Nonempty (φ (UnitaryCorep.trivial G) ≅ UnitaryCorep.trivial H) ∧
      (∀ V W, Nonempty (φ V ≅ φ W) → Nonempty (V ≅ W)) ∧
      (∀ V, V.IsIrreducible → (φ V).IsIrreducible) ∧
      (∀ W, ∃ V, Nonempty (φ V ≅ W)) ∧
      ∀ U V W, Nonempty ((U.tensor V ⟶ W) ≃ₗ[ℂ] ((φ U).tensor (φ V) ⟶ φ W)) := by
  obtain ⟨F, _, _, _, _, -⟩ := h
  refine ⟨F.obj, ⟨(Functor.Monoidal.εIso F).symm⟩, fun V W ⟨e⟩ => ⟨F.preimageIso e⟩,
    fun V hV => ⟨fun h0 => ?_, fun g => ?_⟩, fun W => ⟨F.objPreimage W, ⟨F.objObjPreimageIso W⟩⟩,
    fun U V W => ?_⟩
  · have hid : F.map (𝟙 V) = 0 := by
      rw [F.map_id]
      exact hom_ext (Matrix.ext fun i => absurd i.2 (by omega))
    have h1 := congrFun (congrFun (congrArg Hom.matrix (F.map_injective (hid.trans (F.map_zero _ _).symm)))
      ⟨0, Nat.pos_of_ne_zero hV.1⟩) ⟨0, Nat.pos_of_ne_zero hV.1⟩
    simp at h1
  · obtain ⟨f, rfl⟩ := F.map_surjective g
    obtain ⟨c, rfl⟩ := hV.2 f
    exact ⟨c, by rw [F.map_smul, F.map_id]⟩
  · exact ⟨(LinearEquiv.ofBijective (F.mapLinearMap ℂ)
      ⟨fun a b hab => F.map_injective hab, fun g => F.map_surjective g⟩).trans
      (Linear.homCongr ℂ (Functor.Monoidal.μIso F U V).symm (Iso.refl (F.obj W)))⟩

/-- The coefficient of a tensor product of characters of the free group is the product in the
order of the factors. -/
theorem tensor_gen_order {k : ℕ} (i j : Fin k) (V W : UnitaryCorep (freeGroupDual k))
    (hV : ∀ a b, V.mat a b = FreeGroupDual.gen i) (hW : ∀ a b, W.mat a b = FreeGroupDual.gen j)
    (p q : Fin (V.tensor W).dim) :
    (V.tensor W).mat p q = (FreeGroupDual.gen i * FreeGroupDual.gen j :
      UniversalCStarAlgebra (FreeGroupDual.isBoundedRelations k)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective q
  exact ((tensor_spec V W).2 a b c d).trans (congrArg₂ (· * ·) (hV a c) (hW b d))

/-- The tensor product is not commutative up to equivalence: on the dual of the free group two
generators tensored in the two orders are inequivalent. -/
theorem exists_tensor_not_comm :
    ∃ (G : CompactMatrixQuantumGroup.{0} 2) (V W : UnitaryCorep G),
      IsEmpty (V.tensor W ≅ W.tensor V) :=
  ⟨freeGroupDual 2, FreeGroupDual.genCorep 0, FreeGroupDual.genCorep 1,
    FreeGroupDual.isEmpty_tensor_comm_iso (by decide)⟩

/-- The invariant vectors of the square of the fundamental corepresentation of `O⁺(F)` are the
multiples of `t_F = ∑ i, eᵢ ⊗ F eᵢ`, and `t_F` is not zero. -/
theorem intertwiners_trivial_fundamental_sq {m : ℕ} [NeZero m] {F : GL (Fin m) ℂ} {c : ℝ}
    (hF : IsAdmissibleParameter F c) :
    intertwiners (UnitaryCorep.trivial (freeOrthogonal F))
        ((fundamental (freeOrthogonal F)).tensor (fundamental (freeOrthogonal F))) =
      Submodule.span ℂ {FreeOrth.invariantVector F} ∧
    Module.finrank ℂ (intertwiners (UnitaryCorep.trivial (freeOrthogonal F))
      ((fundamental (freeOrthogonal F)).tensor (fundamental (freeOrthogonal F)))) = 1 :=
  ⟨FreeOrth.intertwiners_trivial_fundamental_sq hF,
    FreeOrth.finrank_intertwiners_trivial_fundamental_sq hF⟩

/-- The fundamental corepresentation of `SU_q(2)` is two-dimensional and irreducible. -/
theorem isIrreducible_fundamental_SUq (q : ℝ) (hq : q ≠ 0) :
    (fundamental (SUq q hq)).dim = 2 ∧ (fundamental (SUq q hq)).IsIrreducible :=
  ⟨rfl, UnitaryCorep.isIrreducible_fundamental_SUq q hq⟩

/-- A dual of a free group is monoidally equivalent to no quantum group of functions on a group. -/
theorem not_isMonoidallyEquivalent_freeGroupDual :
    ¬IsMonoidallyEquivalent (freeGroupDual 2) signGroup :=
  CompactMatrixQuantumGroup.not_isMonoidallyEquivalent_freeGroupDual le_rfl
    fun a b => @mul_comm (ℂ × ℂ) _ a b

/-- Monoidal equivalence is more than an equivalence of linear dagger categories: the corepresentation
categories of the cyclic group of order four and of Klein's four-group are equivalent as such, and
the two are not monoidally equivalent. -/
theorem not_isMonoidallyEquivalent_cyclicFour_kleinFour :
    ¬IsMonoidallyEquivalent cyclicFour kleinFour :=
  CompactMatrixQuantumGroup.not_isMonoidallyEquivalent_cyclicFour_kleinFour

/-- The categories of the last test are equivalent as linear dagger categories. -/
theorem exists_linearEquivalence_cyclicFour_kleinFour :
    ∃ (F : UnitaryCorep cyclicFour ⥤ UnitaryCorep kleinFour) (_ : F.Additive),
      F.Linear ℂ ∧ F.IsEquivalence ∧ TensorCat.IsDaggerFunctor F :=
  CompactMatrixQuantumGroup.exists_linearEquivalence_cyclicFour_kleinFour

end CorepresentationSanity

end
