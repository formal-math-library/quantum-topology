import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LatticeBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Parameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Representation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.SimpleModule

/-!
# Lattices in the simple modules of dominant weights

For scalings `d i = c * D.d i` the simple module of dominant highest weight `l` of the quantum
group at `q = exp (c ℏ / 2)` over Laurent series has a basis of weight vectors spanning over
`k⟦ℏ⟧` the words in the `F i` applied to the highest weight vector. The series are stable under
all generators, so the module gives a representation of `U_ℏ` in which the `H i` are diagonal.

## Main definitions

* `Canon.FormalQuantumGroup.LatticeRep`: a representation of `U_ℏ` with diagonal `H i` and the
  representation of the quantum group over Laurent series that it gives.

## Main results

* `Canon.FormalQuantumGroup.exists_latticeRep`: the representation of a dominant weight.
-/

noncomputable section

open Finsupp Matrix PowerSeries

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k]

/-- A representation of `U_ℏ` by series of matrices in which every `H i` is diagonal and constant,
with the representation that it gives of the quantum group at `q = exp (c ℏ / 2)`. -/
structure LatticeRep (D : CartanDatum I) (c : k) (d : I → kˣ) (n : ℕ) extends
    MatrixRep D.a d n where
  /-- The weight of each basis vector. -/
  weight : Fin n → I → ℤ
  /-- The representation over Laurent series. -/
  rep : QuantumGroup D.rootLattice (laurentParam c) →ₐ[LaurentSeries k]
    Matrix (Fin n) (Fin n) (LaurentSeries k)
  /-- `H i` is diagonal. -/
  action_H : ∀ i, action (freeH i) = PowerSeries.C (Matrix.diagonal fun a => (weight a i : k))
  /-- `E i` acts by the series of its symbol. -/
  rep_E : ∀ i, rep (QuantumGroup.E i) = laurentMatrix k (Fin n) (action (freeE i))
  /-- `F i` acts by the series of its symbol. -/
  rep_F : ∀ i, rep (QuantumGroup.F i) = laurentMatrix k (Fin n) (action (freeF i))
  /-- `K γ` acts by the powers of `q`. -/
  rep_K : ∀ γ, rep (QuantumGroup.K γ) = Matrix.diagonal fun a =>
    (((laurentParam c) ^ D.weightPairing (weight a) γ : (LaurentSeries k)ˣ) : LaurentSeries k)

/-- The series of matrices with given entries. -/
def seriesOfEntries {n : Type*} (M : Matrix n n (PowerSeries k)) :
    PowerSeries (Matrix n n k) :=
  PowerSeries.mk fun m => M.map (coeff m)

omit [Algebra ℚ k] in
/-- The Laurent series of the series with given entries are those entries. -/
lemma laurentMatrix_seriesOfEntries {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (PowerSeries k)) :
    laurentMatrix k n (seriesOfEntries M) = M.map (algebraMap (PowerSeries k) (LaurentSeries k)) :=
  Matrix.ext fun a b => congrArg (HahnSeries.ofPowerSeries ℤ k)
    (PowerSeries.ext fun m => by simp [seriesOfEntries])

/-- At a diagonal matrix of integers the series `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` is diagonal. -/
lemma laurentMatrix_kRatio_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : I → kˣ) (i : I)
    (v : n → k) :
    laurentMatrix k n (kRatio d i (Matrix.diagonal v)) = Matrix.diagonal fun a =>
      algebraMap (PowerSeries k) (LaurentSeries k) (kRatio d i (v a)) := by
  have hd := mapAlgHom_kRatio d (Matrix.diagonalAlgHom k : (n → k) →ₐ[k] Matrix n n k) i v
  simp only [Matrix.diagonalAlgHom_apply] at hd
  refine Matrix.ext fun a b => ?_
  rw [laurentMatrix_apply, ← hd]
  rcases eq_or_ne a b with rfl | hab
  · rw [Matrix.diagonal_apply_eq]
    refine congrArg (HahnSeries.ofPowerSeries ℤ k) (PowerSeries.ext fun m => ?_)
    have he := mapAlgHom_kRatio d (Pi.evalAlgHom k (fun _ : n => k) a) i v
    simp only [Pi.evalAlgHom_apply] at he
    rw [← he]
    simp [mapAlgHom_apply]
  · rw [Matrix.diagonal_apply_ne _ hab, show matrixEntry a b (mapAlgHom
        (Matrix.diagonalAlgHom k : (n → k) →ₐ[k] Matrix n n k) (kRatio d i v)) = 0 from
      PowerSeries.ext fun m => by simp [mapAlgHom_apply, Matrix.diagonal_apply_ne _ hab],
      map_zero]

namespace LatticeRep

variable {D : CartanDatum I} {c : k} {d : I → kˣ}

/-- An entry of the matrix of `E j` between weights not differing by `α_j` vanishes. -/
lemma rep_E_eq_zero_of_ne {n : ℕ}
    (ρ : QuantumGroup D.rootLattice (laurentParam c) →ₐ[LaurentSeries k]
      Matrix (Fin n) (Fin n) (LaurentSeries k)) (μ : Fin n → I → ℤ)
    (hK : ∀ γ, ρ (QuantumGroup.K γ) = Matrix.diagonal fun a =>
      (((laurentParam c) ^ D.weightPairing (μ a) γ : (LaurentSeries k)ˣ) : LaurentSeries k))
    (hc : c ≠ 0) (j : I) {a b : Fin n} :
    (μ a ≠ μ b + D.weightLattice.root j → ρ (QuantumGroup.E j) a b = 0) ∧
      (μ a ≠ μ b - D.weightLattice.root j → ρ (QuantumGroup.F j) a b = 0) := by
  have hinj : ∀ x y : ℤ, ((laurentParam c ^ x : (LaurentSeries k)ˣ) : LaurentSeries k) =
      (laurentParam c ^ y : (LaurentSeries k)ˣ) → x = y := fun x y e =>
    injective_zpow_iff_not_isOfFinOrder.2 (fun hf => by
      obtain ⟨m, hm, em⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
      exact laurentParam_pow_ne_one hc m hm em) (Units.ext e)
  have key : ∀ (x : QuantumGroup D.rootLattice (laurentParam c)) (s : ℤ),
      (∀ γ, (QuantumGroup.K γ : QuantumGroup D.rootLattice (laurentParam c)) * x =
        (((laurentParam c) ^ (s * ((D.d j : ℤ) * D.rootLattice.coroot j γ)) :
          (LaurentSeries k)ˣ) : LaurentSeries k) • (x * QuantumGroup.K γ)) →
      μ a ≠ μ b + s • D.weightLattice.root j → ρ x a b = 0 := by
    intro x s hx hne
    by_contra h0
    refine hne (funext fun i => ?_)
    have e := congrFun (congrFun (congrArg ρ (hx (single i 1))) a) b
    rw [map_mul, map_smul, map_mul, hK, Matrix.smul_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, smul_eq_mul] at e
    have e' := hinj _ (s * ((D.d j : ℤ) * D.rootLattice.coroot j (single i 1)) +
      D.weightPairing (μ b) (single i 1)) (mul_right_cancel₀ h0 (by
        rw [e, _root_.zpow_add, Units.val_mul]; ring))
    rw [D.weightPairing_single, D.weightPairing_single, D.rootLattice_coroot_single,
      one_mul, one_mul] at e'
    have hd : (D.d i : ℤ) ≠ 0 := by exact_mod_cast (D.d_pos i).ne'
    have h2 := D.symmetrizable j i
    refine mul_left_cancel₀ hd ?_
    simp only [Pi.add_apply, Pi.smul_apply, CartanDatum.weightLattice, smul_eq_mul]
    linear_combination e' + s * h2
  exact ⟨fun hne => key _ 1 (fun γ => by rw [one_mul]; exact QuantumGroup.K_mul_E γ j)
      (by rwa [one_smul]),
    fun hne => key _ (-1) (fun γ => by rw [neg_one_mul]; exact QuantumGroup.K_mul_F γ j)
      (by rwa [neg_one_smul, ← sub_eq_add_neg])⟩

/-- A representation over Laurent series with diagonal `K γ` and series as the matrices of the
generators gives a lattice representation. -/
def ofRep {n : ℕ} (hc : c ≠ 0) (hd : ∀ i, (d i : k) = c * D.d i) (μ : Fin n → I → ℤ)
    (ρ : QuantumGroup D.rootLattice (laurentParam c) →ₐ[LaurentSeries k]
      Matrix (Fin n) (Fin n) (LaurentSeries k))
    (xE xF : I → PowerSeries (Matrix (Fin n) (Fin n) k))
    (hE : ∀ i, ρ (QuantumGroup.E i) = laurentMatrix k (Fin n) (xE i))
    (hF : ∀ i, ρ (QuantumGroup.F i) = laurentMatrix k (Fin n) (xF i))
    (hK : ∀ γ, ρ (QuantumGroup.K γ) = Matrix.diagonal fun a =>
      (((laurentParam c) ^ D.weightPairing (μ a) γ : (LaurentSeries k)ˣ) : LaurentSeries k)) :
    LatticeRep D c d n where
  action := FreeAlgebra.lift k (Sum.elim
    (fun i => PowerSeries.C (Matrix.diagonal fun a => (μ a i : k))) (Sum.elim xE xF))
  weight := μ
  rep := ρ
  action_H i := by simp [freeH]
  rep_E i := by simp [freeE, hE]
  rep_F i := by simp [freeF, hF]
  rep_K := hK
  rel r hr := by
    set φ : Free I k →ₐ[k] PowerSeries (Matrix (Fin n) (Fin n) k) := FreeAlgebra.lift k (Sum.elim
      (fun i => PowerSeries.C (Matrix.diagonal fun a => (μ a i : k))) (Sum.elim xE xF)) with hφ
    have φH : ∀ i, φ (freeH i) = PowerSeries.C (Matrix.diagonal fun a => (μ a i : k)) :=
      fun i => by simp [φ, freeH]
    have φE : ∀ i, φ (freeE i) = xE i := fun i => by simp [φ, freeE]
    have φF : ∀ i, φ (freeF i) = xF i := fun i => by simp [φ, freeF]
    have hCK : ∀ m : ℤ, HahnSeries.C (m : k) = (m : LaurentSeries k) := fun m =>
      map_intCast _ m
    have hH : ∀ i, laurentMatrix k (Fin n)
        (PowerSeries.C (Matrix.diagonal fun a => (μ a i : k))) =
          Matrix.diagonal fun a => (μ a i : LaurentSeries k) := fun i => by
      rw [laurentMatrix_C, Matrix.diagonal_map (map_zero _)]
      simp [hCK]
    have hbr : ∀ (i j : I) (m : ℤ) (x : QuantumGroup D.rootLattice (laurentParam c)),
        (∀ a b, μ a i - μ b i ≠ m → ρ x a b = 0) →
        (Matrix.diagonal fun a => (μ a i : LaurentSeries k)) * ρ x -
          ρ x * (Matrix.diagonal fun a => (μ a i : LaurentSeries k)) =
            (m : LaurentSeries k) • ρ x := by
      intro i j m x hx
      refine Matrix.ext fun a b => ?_
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul]
      by_cases h : μ a i - μ b i = m
      · rw [← h]; push_cast; ring
      · rw [hx a b h]; ring
    have hsmul : ∀ (m : ℤ) (u : PowerSeries (Matrix (Fin n) (Fin n) k)),
        laurentMatrix k (Fin n) ((m : k) • u) = (m : LaurentSeries k) • laurentMatrix k (Fin n) u :=
      fun m u => by
        rw [Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul]
    have hserre : ∀ (X : I → QuantumGroup D.rootLattice (laurentParam c)) (i j : I)
        (f : I → Free I k), (∀ l, laurentMatrix k (Fin n) (φ (f l)) = ρ (X l)) →
        laurentMatrix k (Fin n)
          (HAdic.extend φ (serre d D.a (fun l => PowerSeries.C (f l)) i j)) =
            ρ (D.quantumSerre (laurentParam c) X i j) := fun X i j f hf => by
      rw [CartanDatum.map_quantumSerre, serre, map_sum, map_sum, CartanDatum.quantumSerre]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul (HAdic.extend φ), HAdic.extend_scalarSeries, laurentMatrix_scalarSeries_mul]
      simp only [map_mul, map_pow, HAdic.extend_apply_C, hf, map_neg, map_one, map_qBinom]
      congr 3
      exact map_q_eq_laurentParam_pow (hd i)
    apply laurentMatrix_injective
    rw [map_zero]
    cases hr with
    | H_H i j =>
      rw [HAdic.extend_apply_C, map_sub, map_mul, map_mul, φH, φH, map_sub, map_mul, map_mul, hH,
        hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, sub_eq_zero]
      simp [mul_comm]
    | H_E i j =>
      simp only [HAdic.extend_apply_C, map_sub, map_mul, map_smul, φH, φE, hH, hsmul, ← hE]
      rw [hbr i j (D.a i j) _ fun a b h => (rep_E_eq_zero_of_ne ρ μ hK hc j).1 fun e => h (by
        simp [congrFun e i, CartanDatum.weightLattice]), sub_self]
    | H_F i j =>
      simp only [HAdic.extend_apply_C, map_sub, map_add, map_mul, map_smul, φH, φF, hH, hsmul,
        ← hF]
      rw [hbr i j (-D.a i j) _ fun a b h => (rep_E_eq_zero_of_ne ρ μ hK hc j).2 fun e => h (by
        simp [congrFun e i, CartanDatum.weightLattice]), Int.cast_neg, neg_smul, neg_add_cancel]
    | E_F i j =>
      rw [map_sub, map_sub, HAdic.extend_apply_C, map_sub, map_mul, map_mul, φE, φF, map_sub,
        map_mul, map_mul, ← hE, ← hF, ← map_mul ρ, ← map_mul ρ, ← map_sub ρ, sub_eq_zero]
      split_ifs with hij
      · subst hij
        rw [QuantumGroup.E_mul_F_self, map_smul, map_sub, QuantumGroup.Ki_eq, hK, hK,
          extend_kRatio d φ i (φH i), laurentMatrix_kRatio_diagonal]
        refine Matrix.ext fun a b => ?_
        rcases eq_or_ne a b with rfl | hab
        · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
          rw [map_kRatio_intCast hc (D.d_pos i) (hd i), map_neg,
            show D.rootLattice.root i = single i 1 from rfl, D.weightPairing_single, one_mul,
            _root_.zpow_neg, zpow_mul, zpow_natCast, _root_.zpow_neg]
        · simp [Matrix.diagonal_apply_ne _ hab]
      · rw [QuantumGroup.E_mul_F_of_ne hij, sub_self, map_zero, map_zero, map_zero]
    | serre_E i j hij =>
      rw [hserre QuantumGroup.E i j freeE fun l => by rw [φE, hE],
        QuantumGroup.quantumSerre_E hij, map_zero]
    | serre_F i j hij =>
      rw [hserre QuantumGroup.F i j freeF fun l => by rw [φF, hF],
        QuantumGroup.quantumSerre_F hij, map_zero]

variable {n : ℕ} (Λ : LatticeRep D c d n)

/-- The Laurent series of the value at a word in the symbols of the `F i` are the value of the
word in the `F i`. -/
lemma laurentMatrix_action_word_F (w : List I) :
    laurentMatrix k (Fin n) (Λ.action (w.map freeF).prod) =
      Λ.rep (w.map (QuantumGroup.F (R := D.rootLattice) (q := laurentParam c))).prod := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih, Λ.rep_F]

/-- A lattice representation agrees on the generators with its representation over Laurent
series. -/
lemma evaluates (hd : ∀ i, (d i : k) = c * D.d i) :
    Evaluates D d (laurentParam c) (algebraMap (PowerSeries k) (LaurentSeries k))
      (laurentMatrix k (Fin n)) Λ.action Λ.rep
      fun i => Matrix.diagonal fun a => (Λ.weight a i : k) where
  map_scalar := laurentMatrix_scalarSeries_mul
  map_q i := congrArg Units.val (map_q_eq_laurentParam_pow (hd i))
  symm i j := by
    have h := congrArg (fun z : ℤ => (z : k)) (D.symmetrizable i j)
    push_cast at h
    rw [half, half, hd, hd]
    linear_combination (algebraMap ℚ k (1 / 2) * c) * h
  action_H := Λ.action_H
  commute_H i j := by simp [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, mul_comm]
  map_E i := (Λ.rep_E i).symm
  map_F i := (Λ.rep_F i).symm
  map_Ki i := by
    rw [show half d i • Matrix.diagonal (fun a => (Λ.weight a i : k)) =
        Matrix.diagonal (fun a => (Λ.weight a i : k) * half d i) by
      rw [← Matrix.diagonal_smul]
      congr 1
      funext a
      simp [mul_comm],
      laurentMatrix_expSeries_diagonal, QuantumGroup.Ki_eq, Λ.rep_K]
    refine congrArg Matrix.diagonal (funext fun a => ?_)
    rw [QuantumGroup.formalExp_intCast_mul, show D.rootLattice.root i = single i 1 from rfl,
      D.weightPairing_single, one_mul, _root_.zpow_mul, zpow_natCast, ← map_q_eq_laurentParam_pow
      (hd i), ← map_zpow]
    rfl

/-- At `ℏ = 0` the words in the `F i` applied to a basis vector span, if they do so over
`k⟦ℏ⟧`. -/
lemma span_constantCoeff_word_eq_top {top : Fin n}
    (h : Submodule.span (PowerSeries k)
      (Set.range fun w : List I => fun a => matrixEntry a top (Λ.action (w.map freeF).prod)) = ⊤) :
    Submodule.span k (Set.range fun w : List I => fun a =>
      coeff 0 (Λ.action (w.map freeF).prod) a top) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (fun a => PowerSeries.C (x a)) ∈ Submodule.span (PowerSeries k) (Set.range
      fun w : List I => fun a => matrixEntry a top (Λ.action (w.map freeF).prod)) :=
    h ▸ Submodule.mem_top
  suffices h0 : ∀ y ∈ Submodule.span (PowerSeries k) (Set.range
      fun w : List I => fun a => matrixEntry a top (Λ.action (w.map freeF).prod)),
      (fun a => constantCoeff (y a)) ∈ Submodule.span k (Set.range fun w : List I => fun a =>
        coeff 0 (Λ.action (w.map freeF).prod) a top) by
    simpa only [constantCoeff_C] using h0 _ hx
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    refine Submodule.subset_span ⟨w, funext fun a => ?_⟩
    simp [-coeff_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact zero_mem _
  | add u v _ _ hu hv =>
    simp only [Pi.add_apply, map_add]
    exact add_mem hu hv
  | smul r u _ hu =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ (constantCoeff r) hu

end LatticeRep

open QuantumGroup RootDatum.TriangularModel

variable {D : CartanDatum I} {c : k} {d : I → kˣ} {l : I → ℤ}

/-- A dominant weight gives a lattice representation on the span of the words in the `F i` at
the highest weight vector of its simple module. -/
theorem exists_latticeRep (hD : D.IsFiniteType) (hc : c ≠ 0)
    (hd : ∀ i, (d i : k) = c * D.d i) (hl : D.weightLattice.IsDominant l) :
    ∃ (n : ℕ) (Λ : LatticeRep D c d n)
      (e : DominantModule D (laurentParam c) l ≃ₗ[LaurentSeries k] Fin n → LaurentSeries k)
      (top : Fin n), Λ.weight top = l ∧
      (∀ (x : QuantumGroup D.rootLattice (laurentParam c)) v, e (x • v) = Λ.rep x *ᵥ e v) ∧
      e ((singularSubmodule D (laurentParam c) l).mkQ (Verma.mk D (laurentParam c) l 1)) =
        Pi.single top 1 ∧
      Submodule.span (PowerSeries k)
        (Set.range fun w : List I => fun a => matrixEntry a top (Λ.action (w.map freeF).prod)) =
          ⊤ := by
  classical
  have := hD.1
  set q' := laurentParam c with hq'
  have hq : ∀ n : ℕ, 0 < n → q' ^ n ≠ 1 := laurentParam_pow_ne_one hc
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q') (l := l)
  have hv0 := generator_ne_zero (D := D) (q := q') hl hq
  have := finiteDimensional_dominantModule (D := D) (q := q') hl hq hD
  set V := DominantModule D q' l
  set v := (singularSubmodule D q' l).mkQ (Verma.mk D q' l 1)
  let _ : Module (PowerSeries k) V :=
    Module.compHom V (algebraMap (PowerSeries k) (LaurentSeries k))
  have : IsScalarTower (PowerSeries k) (LaurentSeries k) V :=
    ⟨fun r a x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let wd : List I → V := fun w => (w.map (QuantumGroup.F (R := D.rootLattice) (q := q'))).prod • v
  have hwd : ∀ i w, (QuantumGroup.F i : QuantumGroup D.rootLattice q') • wd w = wd (i :: w) :=
    fun i w => by
    simp [wd, mul_smul]
  have hdeg : ∀ w, wd w ∈ weightSpace D q' V (l - D.weightLattice.rootHom (Pos.wordDegree w)) := by
    intro w
    induction w with
    | nil => simpa [wd] using hv
    | cons i w ih =>
      rw [← hwd, Pos.wordDegree_cons, map_add, rootHom_single_one,
        show l - (D.weightLattice.root i + D.weightLattice.rootHom (Pos.wordDegree w)) =
          l - D.weightLattice.rootHom (Pos.wordDegree w) - D.weightLattice.root i by abel]
      exact F_smul_mem_weightSpace ih i
  set L : Submodule (PowerSeries k) V := Submodule.span (PowerSeries k) (Set.range wd)
  have hF : ∀ i, ∀ x ∈ L, (QuantumGroup.F i : QuantumGroup D.rootLattice q') • x ∈ L := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact hwd i w ▸ Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul r a _ ha =>
      rw [← algebraMap_smul (LaurentSeries k) r a, smul_algebra_smul, algebraMap_smul]
      exact Submodule.smul_mem _ r ha
  have hEwd : ∀ i w, (QuantumGroup.E i : QuantumGroup D.rootLattice q') • wd w ∈ L := by
    intro i w
    induction w with
    | nil => simp [wd, hE]
    | cons j w ih =>
      rw [← hwd]
      rcases eq_or_ne i j with rfl | hij
      · rw [smul_smul, ← sub_add_cancel ((QuantumGroup.E i : QuantumGroup D.rootLattice q') *
            QuantumGroup.F i) (QuantumGroup.F i * QuantumGroup.E i),
          E_mul_F_self, add_smul, smul_assoc, sub_smul, mul_smul, Ki_eq,
          K_smul_of_mem_weightSpace (hdeg w), K_smul_of_mem_weightSpace (hdeg w), ← sub_smul,
          smul_smul, map_neg, show D.rootLattice.root i = single i 1 from rfl,
          D.weightPairing_single, one_mul,
          _root_.zpow_neg, zpow_mul, zpow_natCast, ← _root_.zpow_neg,
          ← map_kRatio_intCast (d := d) hc (D.d_pos i) (hd i), algebraMap_smul]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)) (hF i _ ih)
      · rw [smul_smul, E_mul_F_of_ne hij, mul_smul]
        exact hF j _ ih
  have hE' : ∀ i, ∀ x ∈ L, (QuantumGroup.E i : QuantumGroup D.rootLattice q') • x ∈ L := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact hEwd i w
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul r a _ ha =>
      rw [← algebraMap_smul (LaurentSeries k) r a, smul_algebra_smul, algebraMap_smul]
      exact Submodule.smul_mem _ r ha
  -- The non-zero words, sorted by weight.
  let S := {μ : I → ℤ // weightSpace D q' V μ ≠ ⊥}
  have : Finite S := (Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq)).to_subtype
  let G : S → Set V := fun μ => {x | x ≠ 0 ∧ x ∈ Set.range wd ∧ x ∈ weightSpace D q' V μ.1}
  have hshort : {w : List I | wd w ≠ 0}.Finite := by
    have hfin : {η : I →₀ ℤ | weightSpace D q' V (l - D.weightLattice.rootHom η) ≠ ⊥}.Finite :=
      (Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq)).preimage
        fun a _ b _ h => hD.rootHom_injective (sub_right_injective h)
    obtain ⟨N, hN⟩ := (hfin.image fun η : I →₀ ℤ => (η.sum fun _ m => m).toNat).bddAbove
    have hlen : ∀ w : List I, (Pos.wordDegree w).sum (fun _ m => m) = w.length := by
      intro w
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [Pos.wordDegree_cons, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          sum_single_index rfl, List.length_cons, ih]
        omega
    refine (List.finite_length_le I N).subset fun w hw => ?_
    have hle := hN ⟨_, (Submodule.ne_bot_iff _).2 ⟨_, hdeg w, hw⟩, rfl⟩
    simpa [hlen] using hle
  have hG : ∀ s, (G s).Finite := fun s => (hshort.image wd).subset fun x hx => by
    obtain ⟨w, rfl⟩ := hx.2.1
    exact ⟨w, hx.1, rfl⟩
  have hGL : Submodule.span (PowerSeries k) (⋃ s, G s) = L := by
    refine le_antisymm (Submodule.span_mono fun x hx => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
      exact hs.2.1
    · rintro _ ⟨w, rfl⟩
      by_cases h0 : wd w = 0
      · rw [h0]; exact zero_mem _
      · exact Submodule.subset_span (Set.mem_iUnion.2
          ⟨⟨_, (Submodule.ne_bot_iff _).2 ⟨_, hdeg w, h0⟩⟩, h0, ⟨w, rfl⟩, hdeg w⟩)
  have htop : Submodule.span (LaurentSeries k) (⋃ s, G s) = ⊤ := by
    rw [← Submodule.span_span_of_tower (PowerSeries k), hGL, Submodule.span_span_of_tower]
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨z, rfl⟩ := desc_surjective hv hE hgen x
    obtain ⟨y, rfl⟩ := (Verma.mk D q' l).surjective z
    rw [Verma.desc_mk]
    set S' := Submodule.span (LaurentSeries k) (Set.range wd)
    suffices h : ∀ y : Pos D q', ∀ s ∈ S', negHom D q' y • s ∈ S' from
      h y v (Submodule.subset_span ⟨[], by simp [wd]⟩)
    intro y
    induction y using Pos.induction with
    | algebraMap r => intro s hs; simpa [algebraMap_smul] using S'.smul_mem r hs
    | theta i =>
      intro s hs
      rw [negHom_theta]
      induction hs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w, rfl⟩ := hx
        exact hwd i w ▸ Submodule.subset_span ⟨_, rfl⟩
      | zero => simp
      | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
      | smul r a _ ha => rw [smul_algebra_smul]; exact S'.smul_mem r ha
    | mul a b ha hb => intro s hs; rw [map_mul, mul_smul]; exact ha _ (hb _ hs)
    | add a b ha hb => intro s hs; rw [map_add, add_smul]; exact add_mem (ha _ hs) (hb _ hs)
  obtain ⟨n, b, part, hb, hspan, hsing⟩ := exists_basis_span_eq (R := PowerSeries k)
    (fun s : S => weightSpace D q' V s.1)
    ((iSupIndep_weightSpace hq).comp Subtype.val_injective) G hG (fun s x hx => hx.2.2) htop
  rw [hGL] at hspan
  have hmax : weightSpace D q' V l ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩
  obtain ⟨top, htop'⟩ := hsing ⟨l, hmax⟩ v hv0 (by
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨hx0, ⟨w, rfl⟩, hxl⟩
      by_contra hne
      refine hx0 (Submodule.disjoint_def.1 ((iSupIndep_weightSpace hq).pairwiseDisjoint ?_) _
        (hdeg w) hxl)
      intro e
      have h0 : Pos.wordDegree w = 0 := hD.rootHom_injective (by
        rw [map_zero]; exact sub_eq_self.1 e)
      rcases w with _ | ⟨i, w⟩
      · exact hne (by simp [wd])
      · have h1 := congrArg (fun z : I →₀ ℤ => z i) h0
        have h2 := Pos.wordDegree_nonneg w i
        simp at h1 h2
        omega
    · rintro rfl
      exact ⟨hv0, ⟨[], by simp [wd]⟩, hv⟩)
  let μ : Fin n → I → ℤ := fun a => (part a).1
  have hμtop : μ top = l := by
    by_contra hne
    exact hv0 (Submodule.disjoint_def.1 ((iSupIndep_weightSpace hq).pairwiseDisjoint hne) v
      (htop' ▸ hb top) hv)
  let ρ : QuantumGroup D.rootLattice q' →ₐ[LaurentSeries k]
      Matrix (Fin n) (Fin n) (LaurentSeries k) :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
      (Algebra.lsmul (LaurentSeries k) (LaurentSeries k) V)
  have hρ : ∀ x u, b.equivFun (x • u) = ρ x *ᵥ b.equivFun u := fun x u => by
    have := LinearMap.toMatrix_mulVec_repr b b
      (Algebra.lsmul (LaurentSeries k) (LaurentSeries k) V x) u
    simpa [ρ, LinearMap.toMatrixAlgEquiv] using this.symm
  have hρab : ∀ x a a', ρ x a a' = b.repr (x • b a') a := fun x a a' => by
    simp [ρ, LinearMap.toMatrixAlgEquiv_apply]
  have hent : ∀ x : QuantumGroup D.rootLattice q', (∀ u ∈ L, x • u ∈ L) →
      ∃ M : Matrix (Fin n) (Fin n) (PowerSeries k),
        ρ x = M.map (algebraMap (PowerSeries k) (LaurentSeries k)) := fun x hx => by
    have hxb : ∀ a', x • b a' ∈ Submodule.span (PowerSeries k) (Set.range b) := fun a' =>
      hspan ▸ hx _ (hspan ▸ Submodule.subset_span ⟨a', rfl⟩)
    choose M hM using fun a a' => repr_mem_range_algebraMap b (hxb a') a
    exact ⟨Matrix.of M, Matrix.ext fun a a' => by rw [hρab, Matrix.map_apply]; exact (hM a a').symm⟩
  choose ME hME using fun i => hent (QuantumGroup.E i) (hE' i)
  choose MF hMF using fun i => hent (QuantumGroup.F i) (hF i)
  let Λ : LatticeRep D c d n := LatticeRep.ofRep hc hd μ ρ (fun i => seriesOfEntries (ME i))
    (fun i => seriesOfEntries (MF i))
    (fun i => by rw [laurentMatrix_seriesOfEntries]; exact hME i)
    (fun i => by rw [laurentMatrix_seriesOfEntries]; exact hMF i)
    fun γ => Matrix.ext fun a a' => by
      rw [hρab, K_smul_of_mem_weightSpace (hb a'), map_smul, b.repr_self]
      rcases eq_or_ne a' a with rfl | h
      · simp [μ, q']
      · simp [Matrix.diagonal_apply_ne _ h.symm, h]
  refine ⟨n, Λ, b.equivFun, top, hμtop, hρ, ?_, ?_⟩
  · rw [← htop']
    ext a
    simp [Pi.single_apply, eq_comm]
  · let T := Fintype.linearCombination (PowerSeries k) b
    have hT : Function.Injective T :=
      (b.linearIndependent.restrict_scalars' (PowerSeries k)).fintypeLinearCombination_injective
    refine Submodule.map_injective_of_injective hT ?_
    rw [Submodule.map_top, Fintype.range_linearCombination, hspan, Submodule.map_span,
      ← Set.range_comp]
    refine congrArg (fun f => Submodule.span (PowerSeries k) (Set.range f)) (funext fun w => ?_)
    have hcol : ∀ a, algebraMap (PowerSeries k) (LaurentSeries k)
        (matrixEntry a top (Λ.action (w.map freeF).prod)) = b.repr (wd w) a := fun a => by
      change laurentMatrix k (Fin n) (Λ.action (w.map freeF).prod) a top = _
      rw [LatticeRep.laurentMatrix_action_word_F]
      change ρ _ a top = _
      rw [hρab, htop']
    conv_rhs => rw [← b.sum_repr (wd w)]
    simp only [Function.comp_apply, T, Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [← hcol, algebraMap_smul]

end Canon.FormalQuantumGroup

end
