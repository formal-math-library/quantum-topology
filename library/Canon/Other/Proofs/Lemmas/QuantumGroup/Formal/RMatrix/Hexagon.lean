import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.Intertwine

/-!
# The hexagon identities of the quantum group on a triple of representations

Let `π₁`, `π₂`, `π₃` be representations of a quantum group on one space with commuting images, and
let an R-matrix of two of them be the quasi-R-matrix times a Cartan operator. The two sides of
`(Δ ⊗ 1) R = R₁₃ R₂₃` intertwine the same pair of actions and agree on the vectors killed by the
root vectors in the `F i` of the third representation, so they agree on what those vectors generate
under the `E i` of that representation. The other identity is dual, with the first representation.

The comultiplication is the one with `Δ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i` and
`Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i`. It enters through the values of the composed representation on the
generators.

## Main statements

* `Canon.QuantumGroup.eq_of_intertwine`: two operators intertwining the same operators.
* `Canon.QuantumGroup.hexagon_comul_left`: `(Δ ⊗ 1) R = R₁₃ R₂₃`.
* `Canon.QuantumGroup.hexagon_comul_right`: `(1 ⊗ Δ) R = R₁₃ R₁₂`.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

/-- Two operators agree if they intertwine the same operators `a i * e i + b i`, with `a i` and
`b i` in an algebra `P` commuting with the `e i` and `a i` invertible in it, and agree on the
`P`-translates of vectors that generate the space under the `e i`. -/
theorem eq_of_intertwine {ι : Type*} (P : Subalgebra k (Module.End k M)) (S : Set M)
    (e a b σ : ι → Module.End k M) {X Y : Module.End k M}
    (he : ∀ i, ∀ p ∈ P, Commute (e i) p) (ha : ∀ i, ∃ a' ∈ P, a i * a' = 1)
    (hb : ∀ i, b i ∈ P) (hX : ∀ i, X * (a i * e i + b i) = σ i * X)
    (hY : ∀ i, Y * (a i * e i + b i) = σ i * Y)
    (hS : ∀ p ∈ P, ∀ s ∈ S, X (p s) = Y (p s))
    (hgen : ∀ W : Submodule k M, S ⊆ W → (∀ i, ∀ v ∈ W, e i v ∈ W) → W = ⊤) : X = Y := by
  let W : Submodule k M := ⨅ p : P, (LinearMap.eqLocus X Y).comap (p : Module.End k M)
  have mem : ∀ v, v ∈ W ↔ ∀ p ∈ P, X (p v) = Y (p v) := fun v => by
    simp [W, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  have hW : W = ⊤ := hgen W (fun s hs => (mem s).2 fun p hp => hS p hp s hs) fun i v hv => by
    refine (mem _).2 fun p hp => ?_
    obtain ⟨a', ha'P, ha'⟩ := ha i
    have hpa : a' * p ∈ P := mul_mem ha'P hp
    have split : p (e i v) = (a i * e i + b i) ((a' * p) v) - (b i * (a' * p)) v := by
      have h : p * e i = a i * e i * (a' * p) := by
        calc p * e i = a i * a' * (p * e i) := by rw [ha', one_mul]
          _ = a i * ((a' * p) * e i) := by simp only [mul_assoc]
          _ = a i * (e i * (a' * p)) := by rw [(he i _ hpa).eq]
          _ = a i * e i * (a' * p) := (mul_assoc _ _ _).symm
      simpa using LinearMap.congr_fun h v
    have h1 : X ((a i * e i + b i) ((a' * p) v)) = Y ((a i * e i + b i) ((a' * p) v)) := by
      calc _ = σ i (X ((a' * p) v)) := LinearMap.congr_fun (hX i) _
        _ = σ i (Y ((a' * p) v)) := congrArg _ ((mem v).1 hv _ hpa)
        _ = _ := (LinearMap.congr_fun (hY i) _).symm
    rw [split, map_sub, map_sub, h1, (mem v).1 hv _ (mul_mem (hb i) hpa)]
  exact LinearMap.ext fun v => by simpa using (mem v).1 (hW ▸ Submodule.mem_top) 1 (one_mem P)

/-- A product of operators fixing a vector fixes it. -/
private theorem list_prod_apply_eq {v : M} : ∀ {l : List (Module.End k M)},
    (∀ x ∈ l, x v = v) → l.prod v = v
  | [], _ => rfl
  | x :: l, h => by
    rw [List.prod_cons, Module.End.mul_apply,
      list_prod_apply_eq fun y hy => h y (List.mem_cons_of_mem _ hy), h x List.mem_cons_self]

variable {I : Type*} {D : CartanDatum I} {q : kˣ}

variable (π π' : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M) {N : ℕ} (w : List I)

/-- The R-matrix of two representations with a given Cartan operator. -/
def pairR (N : ℕ) (C : Module.End k M) : Module.End k M := quasiRMatrix π π' N w * C

/-- A vector killed by the root vectors in the `F i` of the second representation is fixed by the
quasi-R-matrix. -/
theorem quasiRMatrix_apply_of_lowest (hN : 0 < N) {v : M}
    (hv : ∀ r, π' (rootVectorF D.rootLattice q w r) v = 0) :
    quasiRMatrix π π' N w v = v := by
  rw [quasiRMatrix]
  refine list_prod_apply_eq fun x hx => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
  rw [LinearMap.sum_apply, Finset.sum_eq_single 0]
  · simp [quasiRCoefficient, qFactorial]
  · intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [pow_succ, hv r]
  · simp [hN.ne']

/-- A vector killed by the root vectors in the `E i` of the first representation is fixed by the
quasi-R-matrix. -/
theorem quasiRMatrix_apply_of_highest (hc : ∀ x y, Commute (π x) (π' y)) (hN : 0 < N) {v : M}
    (hv : ∀ r, π (rootVectorE D.rootLattice q w r) v = 0) :
    quasiRMatrix π π' N w v = v := by
  rw [quasiRMatrix]
  refine list_prod_apply_eq fun x hx => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
  rw [LinearMap.sum_apply, Finset.sum_eq_single 0]
  · simp [quasiRCoefficient, qFactorial]
  · intro n _ hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [(hc _ _).eq]
    simp [pow_succ, hv r]
  · simp [hN.ne']

variable {π π'} {w}

/-- What commutes with both representations commutes with their quasi-R-matrix. -/
theorem commute_quasiRMatrix {z : Module.End k M} (h : ∀ x, Commute (π x) z)
    (h' : ∀ x, Commute (π' x) z) : Commute (quasiRMatrix π π' N w) z := by
  rw [quasiRMatrix]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
  exact Commute.sum_left _ _ _ fun n _ => ((h _).mul_left (h' _)).smul_left _

/-- What commutes with both representations and the Cartan operator commutes with the
R-matrix. -/
theorem commute_pairR {C z : Module.End k M} (h : ∀ x, Commute (π x) z)
    (h' : ∀ x, Commute (π' x) z) (hC : Commute C z) : Commute (pairR π π' w N C) z :=
  (commute_quasiRMatrix h h').mul_left hC

/-- A Cartan factor keeps the vectors killed by the root vectors in the `F i` of the second
representation. -/
theorem IsCartanFactor.rootVectorF_apply_eq_zero (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hD : D.IsFiniteType) (hw : D.IsReducedWord w) (hc : ∀ x y, Commute (π x) (π' y))
    {C : Module.End k M} (hC : IsCartanFactor π π' C) {v : M}
    (hv : ∀ r, π' (rootVectorF D.rootLattice q w r) v = 0) (r : Fin w.length) :
    π' (rootVectorF D.rootLattice q w r) (C v) = 0 := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := k) (q := q) hq hD hw
  choose c hc0 hF using exists_rootVectorF_eq_smul_flipHom (q := q) hq hD hw
  set x := rootVectorE D.rootLattice q w r
  have hg := mul_posHom_of_shift (π'.comp (flipHom D.rootLattice q))
    (fun γ => π (K (-γ)) * C) (fun j γ => by
      rw [AlgHom.comp_apply, flipHom_E, mul_assoc, hC.right_F, ← mul_assoc, ← mul_assoc, ← map_mul,
        K_mul_K, (hc _ _).eq, mul_assoc, neg_add]
      rfl) (B.mem_degree r) 0
  simp only [B.posHom_vec, AlgHom.comp_apply, neg_zero, K_zero, map_one, one_mul, zero_add] at hg
  have hx : π' (flipHom D.rootLattice q x) v = 0 := by
    have := hv r
    rw [hF, map_smul, LinearMap.smul_apply] at this
    exact (smul_eq_zero.1 this).resolve_left (hc0 r)
  have key : π' (flipHom D.rootLattice q x) * C =
      π (K (D.wordRoot w r)) * (C * π' (flipHom D.rootLattice q x)) := by
    rw [hg, ← mul_assoc (π' _), ← (hc _ _).eq, ← mul_assoc (π _), ← mul_assoc (π _), ← map_mul,
      K_mul_K, add_neg_cancel, K_zero, map_one, one_mul]
  rw [hF, map_smul, LinearMap.smul_apply, ← Module.End.mul_apply, key, Module.End.mul_apply,
    Module.End.mul_apply, hx, map_zero, map_zero, smul_zero]

/-- A Cartan factor keeps the vectors killed by the root vectors in the `E i` of the first
representation. -/
theorem IsCartanFactor.rootVectorE_apply_eq_zero (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hD : D.IsFiniteType) (hw : D.IsReducedWord w) (hc : ∀ x y, Commute (π x) (π' y))
    {C : Module.End k M} (hC : IsCartanFactor π π' C) {v : M}
    (hv : ∀ r, π (rootVectorE D.rootLattice q w r) v = 0) (r : Fin w.length) :
    π (rootVectorE D.rootLattice q w r) (C v) = 0 := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := k) (q := q) hq hD hw
  set x := rootVectorE D.rootLattice q w r
  have hg := mul_posHom_of_shift π (fun γ => π' (K γ) * C) (fun j γ => by
      rw [mul_assoc, hC.left_E, ← mul_assoc, ← mul_assoc, ← (hc _ _).eq, mul_assoc (π _), ← map_mul,
        Ki_eq, K_mul_K, mul_assoc]
      rfl) (B.mem_degree r) 0
  rw [B.posHom_vec, zero_add, K_zero, map_one, one_mul] at hg
  have key : π x * C = π' (K (-D.wordRoot w r)) * (C * π x) := by
    rw [hg, ← mul_assoc (π x), (hc x _).eq, ← mul_assoc (π' _), ← mul_assoc (π' _), ← map_mul,
      K_mul_K, neg_add_cancel, K_zero, map_one, one_mul]
  rw [← Module.End.mul_apply, key, Module.End.mul_apply, Module.End.mul_apply, hv r, map_zero,
    map_zero]

variable {π₁ π₂ π₃ : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M}
  {C₁₂ C₁₃ C₂₃ : Module.End k M}

/-- The inverse of `K i` times `K i` in a representation. -/
theorem map_Ki_neg_mul (ρ : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M) (i : I) :
    ρ (K (-D.rootLattice.root i)) * ρ (Ki i) = 1 ∧
      ρ (Ki i) * ρ (K (-D.rootLattice.root i)) = 1 := by
  simp only [Ki_eq, ← map_mul, K_mul_K, neg_add_cancel, add_neg_cancel, K_zero, map_one, and_self]

/-- The Cartan factors of `π₁, π₃` and of `π₂, π₃` compose to one of the comultiplication of
`π₁, π₂` and of `π₃`. -/
theorem IsCartanFactor.comul_left {π₁₂ : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M}
    (hE : ∀ i, π₁₂ (E i) = π₁ (E i) + π₁ (K (-D.rootLattice.root i)) * π₂ (E i))
    (hF : ∀ i, π₁₂ (F i) = π₁ (F i) * π₂ (Ki i) + π₂ (F i))
    (hK : ∀ γ, π₁₂ (K γ) = π₁ (K γ) * π₂ (K γ))
    (c₁₂ : ∀ x y, Commute (π₁ x) (π₂ y)) (c₂₃ : ∀ x y, Commute (π₂ x) (π₃ y))
    (h₁₃ : IsCartanFactor π₁ π₃ C₁₃) (h₂₃ : IsCartanFactor π₂ π₃ C₂₃)
    (hC₁₃ : ∀ x, Commute (π₂ x) C₁₃) (hC₂₃ : ∀ x, Commute (π₁ x) C₂₃) :
    IsCartanFactor π₁₂ π₃ (C₁₃ * C₂₃) where
  left_E j := by
    rw [hE]
    have h₁ := SemiconjBy.mul_left (h₁₃.left_E j : SemiconjBy _ _ _) (hC₂₃ (E j)).symm
    have h₂ := ((h₁₃.left_K (-D.rootLattice.root j)).semiconjBy.mul_right
      ((hC₁₃ (E j)).symm.mul_right (h₁₃.right_K _)).semiconjBy).mul_left
      ((hC₂₃ _).symm.semiconjBy.mul_right (h₂₃.left_E j))
    exact (h₁.add_right h₂).eq.trans (by noncomm_ring)
  left_F j := by
    rw [hF]
    have h₁ := (SemiconjBy.mul_right (h₁₃.left_F j : SemiconjBy _ _ _)
      (hC₁₃ (Ki j)).symm.semiconjBy).mul_left
      ((hC₂₃ (F j)).symm.semiconjBy.mul_right (h₂₃.left_K _).semiconjBy)
    have h₂ := ((hC₁₃ (F j)).symm.mul_right (h₁₃.right_K _)).semiconjBy.mul_left (h₂₃.left_F j)
    refine (h₁.add_right h₂).eq.trans ?_
    rw [Ki_eq, mul_assoc (π₁ (F j)), ← (c₂₃ _ _).eq]
    noncomm_ring
  right_E j := by
    rw [Ki_eq, hK]
    refine (((hC₁₃ _).symm.semiconjBy.mul_right (h₁₃.right_E j)).mul_left
      (h₂₃.right_E j)).eq.trans ?_
    rw [Ki_eq, (c₁₂ _ _).eq]
    simp only [mul_assoc]
  right_F j := by
    rw [hK]
    refine (((hC₁₃ _).symm.semiconjBy.mul_right (h₁₃.right_F j)).mul_left
      (h₂₃.right_F j)).eq.trans ?_
    rw [(c₁₂ _ _).eq]
    simp only [mul_assoc]
  left_K γ := by
    rw [hK]
    exact (((h₁₃.left_K γ).mul_right (hC₁₃ _).symm)).mul_left
      ((hC₂₃ _).symm.mul_right (h₂₃.left_K γ))
  right_K γ := (h₁₃.right_K γ).mul_left (h₂₃.right_K γ)

/-- The Cartan factors of `π₁, π₂` and of `π₁, π₃` compose to one of `π₁` and of the
comultiplication of `π₂, π₃`. -/
theorem IsCartanFactor.comul_right {π₂₃ : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M}
    (hE : ∀ i, π₂₃ (E i) = π₂ (E i) + π₂ (K (-D.rootLattice.root i)) * π₃ (E i))
    (hF : ∀ i, π₂₃ (F i) = π₂ (F i) * π₃ (Ki i) + π₃ (F i))
    (hK : ∀ γ, π₂₃ (K γ) = π₂ (K γ) * π₃ (K γ))
    (c₁₂ : ∀ x y, Commute (π₁ x) (π₂ y)) (c₂₃ : ∀ x y, Commute (π₂ x) (π₃ y))
    (h₁₂ : IsCartanFactor π₁ π₂ C₁₂) (h₁₃ : IsCartanFactor π₁ π₃ C₁₃)
    (hC₁₂ : ∀ x, Commute (π₃ x) C₁₂) (hC₁₃ : ∀ x, Commute (π₂ x) C₁₃) :
    IsCartanFactor π₁ π₂₃ (C₁₃ * C₁₂) where
  left_E j := by
    rw [Ki_eq, hK]
    refine ((SemiconjBy.mul_right (h₁₃.left_E j : SemiconjBy _ _ _)
      (hC₁₃ _).symm.semiconjBy).mul_left (h₁₂.left_E j)).eq.trans ?_
    rw [Ki_eq, mul_assoc (π₁ (E j)), ← (c₂₃ _ _).eq]
  left_F j := by
    rw [hK]
    refine ((SemiconjBy.mul_right (h₁₃.left_F j : SemiconjBy _ _ _)
      (hC₁₃ _).symm.semiconjBy).mul_left (h₁₂.left_F j)).eq.trans ?_
    rw [mul_assoc (π₁ (F j)), ← (c₂₃ _ _).eq]
  right_E j := by
    rw [hE]
    have h₁ := ((h₁₃.left_K _).mul_right (hC₁₃ (E j)).symm).semiconjBy.mul_left (h₁₂.right_E j)
    have h₂ := ((hC₁₃ (K (-D.rootLattice.root j))).symm.semiconjBy.mul_right
      (h₁₃.right_E j)).mul_left
      ((h₁₂.right_K _).semiconjBy.mul_right (hC₁₂ (E j)).symm.semiconjBy)
    refine (h₁.add_right h₂).eq.trans ?_
    rw [← mul_assoc (π₂ _), ← (c₁₂ _ _).eq]
    simp only [Ki_eq, mul_add, add_mul, mul_assoc]
  right_F j := by
    rw [hF]
    have h₁ := (((h₁₃.left_K _).mul_right (hC₁₃ (F j)).symm).mul_right
      (h₁₃.right_K _)).semiconjBy.mul_left
      (SemiconjBy.mul_right (h₁₂.right_F j : SemiconjBy _ _ _) (hC₁₂ (Ki j)).symm.semiconjBy)
    have h₂ := SemiconjBy.mul_left (h₁₃.right_F j : SemiconjBy _ _ _) (hC₁₂ (F j)).symm
    exact (h₁.add_right h₂).eq.trans (by simp only [Ki_eq, mul_add, add_mul, mul_assoc])
  left_K γ := (h₁₃.left_K γ).mul_left (h₁₂.left_K γ)
  right_K γ := by
    rw [hK]
    exact ((hC₁₃ _).symm.mul_right (h₁₃.right_K γ)).mul_left
      ((h₁₂.right_K γ).mul_right (hC₁₂ _).symm)

/-- The identity `(Δ ⊗ 1) R = R₁₃ R₂₃` on a triple of representations. The representation `π₁₂`
is the comultiplication followed by the first two; the vectors of `S` are lowest for the third
representation and generate under its `E i`. -/
theorem hexagon_comul_left (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)
    (hw : D.IsLongestWord w) (hN : 0 < N)
    (π₁₂ : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M)
    (hE : ∀ i, π₁₂ (E i) = π₁ (E i) + π₁ (K (-D.rootLattice.root i)) * π₂ (E i))
    (hF : ∀ i, π₁₂ (F i) = π₁ (F i) * π₂ (Ki i) + π₂ (F i))
    (hK : ∀ γ, π₁₂ (K γ) = π₁ (K γ) * π₂ (K γ))
    (c₁₂ : ∀ x y, Commute (π₁ x) (π₂ y)) (c₁₃ : ∀ x y, Commute (π₁ x) (π₃ y))
    (c₂₃ : ∀ x y, Commute (π₂ x) (π₃ y)) (c₃ : ∀ x y, Commute (π₁₂ x) (π₃ y))
    (k₁₃ : IsCartanFactor π₁ π₃ C₁₃) (k₂₃ : IsCartanFactor π₂ π₃ C₂₃)
    (hC₁₃ : ∀ x, Commute (π₂ x) C₁₃) (hC₂₃ : ∀ x, Commute (π₁ x) C₂₃)
    (n₁₃ : IsRootNilpotent π₁ π₃ N w) (n₂₃ : IsRootNilpotent π₂ π₃ N w)
    (n₁₂₃ : IsRootNilpotent π₁₂ π₃ N w)
    {S : Set M} (hS : ∀ v ∈ S, ∀ r, π₃ (rootVectorF D.rootLattice q w r) v = 0)
    (hgen : ∀ W : Submodule k M, S ⊆ W → (∀ i, ∀ v ∈ W, π₃ (E i) v ∈ W) → W = ⊤) :
    pairR π₁₂ π₃ w N (C₁₃ * C₂₃) = pairR π₁ π₃ w N C₁₃ * pairR π₂ π₃ w N C₂₃ := by
  set R₁₃ := pairR π₁ π₃ w N C₁₃
  set R₂₃ := pairR π₂ π₃ w N C₂₃
  have h₁₃ : ∀ i, R₁₃ * _ = _ * R₁₃ := fun i => k₁₃.quasiRMatrix_mul_E hq hD hw c₁₃ n₁₃ i
  have h₁₃K : ∀ γ, Commute R₁₃ _ := fun γ => k₁₃.quasiRMatrix_mul_K hq hD hw c₁₃ (N := N) γ
  have h₂₃ : ∀ i, R₂₃ * _ = _ * R₂₃ := fun i => k₂₃.quasiRMatrix_mul_E hq hD hw c₂₃ n₂₃ i
  have h₁₂₃ := fun i => (IsCartanFactor.comul_left hE hF hK c₁₂ c₂₃ k₁₃ k₂₃ hC₁₃
    hC₂₃).quasiRMatrix_mul_E hq hD hw c₃ n₁₂₃ i
  set P := π₁.range ⊔ π₂.range
  have hP₁ : ∀ x, π₁ x ∈ P := fun x => Algebra.mem_sup_left ⟨x, rfl⟩
  have hP₂ : ∀ x, π₂ x ∈ P := fun x => Algebra.mem_sup_right ⟨x, rfl⟩
  have hP : ∀ y, ∀ p ∈ P, Commute (π₃ y) p := fun y p hp => by
    refine (sup_le ?_ ?_ : P ≤ Subalgebra.centralizer k {π₃ y}) hp (π₃ y) rfl
    · rintro _ ⟨x, rfl⟩ _ rfl
      exact (c₁₃ _ _).symm
    · rintro _ ⟨x, rfl⟩ _ rfl
      exact (c₂₃ _ _).symm
  refine eq_of_intertwine P S (fun i => π₃ (E i))
    (fun i => π₁ (K (-D.rootLattice.root i)) * π₂ (K (-D.rootLattice.root i)))
    (fun i => π₁₂ (E i))
    (fun i => π₃ (E i) + π₃ (K (-D.rootLattice.root i)) * π₁₂ (E i))
    (fun i => hP _) (fun i => ⟨π₂ (Ki i) * π₁ (Ki i), mul_mem (hP₂ _) (hP₁ _), ?_⟩)
    (fun i => by rw [hE]; exact add_mem (hP₁ _) (mul_mem (hP₁ _) (hP₂ _)))
    (fun i => ?_) (fun i => ?_) (fun p hp s hs => ?_) hgen
  · rw [mul_assoc, ← mul_assoc (π₂ _), (map_Ki_neg_mul π₂ i).1, one_mul, (map_Ki_neg_mul π₁ i).1]
  · rw [← hK, add_comm, ← (c₃ _ _).eq]
    exact h₁₂₃ i
  · set e₁ := π₁ (E i)
    set e₂ := π₂ (E i)
    set e₃ := π₃ (E i)
    set l₁ := π₁ (K (-D.rootLattice.root i))
    set l₂ := π₂ (K (-D.rootLattice.root i))
    set l₃ := π₃ (K (-D.rootLattice.root i))
    have a₁ : ∀ x, Commute R₂₃ (π₁ x) := fun x =>
      commute_pairR (fun y => (c₁₂ x y).symm) (fun y => (c₁₃ x y).symm) (hC₂₃ x).symm
    have a₂ : Commute R₁₃ e₂ :=
      commute_pairR (fun y => c₁₂ y _) (fun y => (c₂₃ _ y).symm) (hC₁₃ _).symm
    rw [hE]
    calc R₁₃ * R₂₃ * (l₁ * l₂ * e₃ + (e₁ + l₁ * e₂))
        = R₁₃ * (R₂₃ * e₁ + R₂₃ * l₁ * (e₂ + l₂ * e₃)) := by noncomm_ring
      _ = R₁₃ * (e₁ * R₂₃ + l₁ * (R₂₃ * (e₂ + l₂ * e₃))) := by
        rw [(a₁ _).eq, (a₁ _).eq, mul_assoc l₁]
      _ = (R₁₃ * (e₁ + l₁ * e₃) + R₁₃ * (l₁ * l₃) * e₂) * R₂₃ := by
        rw [h₂₃ i, (c₂₃ (E i) _).eq]; noncomm_ring
      _ = ((e₃ + l₃ * e₁) * R₁₃ + l₁ * l₃ * (R₁₃ * e₂)) * R₂₃ := by
        rw [h₁₃ i, (h₁₃K _).eq, (c₁₃ (E i) _).eq, mul_assoc (l₁ * l₃)]
      _ = (e₃ + l₃ * (e₁ + l₁ * e₂)) * (R₁₃ * R₂₃) := by
        rw [a₂.eq, (c₁₃ _ _).eq]; noncomm_ring
  · have hlp : ∀ r, π₃ (rootVectorF D.rootLattice q w r) (p s) = 0 := fun r => by
      rw [← Module.End.mul_apply, (hP _ p hp).eq, Module.End.mul_apply, hS s hs, map_zero]
    have h2 := k₂₃.rootVectorF_apply_eq_zero hq hD hw.1 c₂₃ hlp
    have h12 := k₁₃.rootVectorF_apply_eq_zero hq hD hw.1 c₁₃ h2
    simp only [R₁₃, R₂₃, pairR, Module.End.mul_apply]
    rw [quasiRMatrix_apply_of_lowest _ _ _ hN h12, quasiRMatrix_apply_of_lowest _ _ _ hN h2,
      quasiRMatrix_apply_of_lowest _ _ _ hN h12]

/-- The identity `(1 ⊗ Δ) R = R₁₃ R₁₂` on a triple of representations. The representation `π₂₃`
is the comultiplication followed by the last two; the vectors of `S` are highest for the first
representation and generate under its `F i`. -/
theorem hexagon_comul_right (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)
    (hw : D.IsLongestWord w) (hN : 0 < N)
    (π₂₃ : QuantumGroup D.rootLattice q →ₐ[k] Module.End k M)
    (hE : ∀ i, π₂₃ (E i) = π₂ (E i) + π₂ (K (-D.rootLattice.root i)) * π₃ (E i))
    (hF : ∀ i, π₂₃ (F i) = π₂ (F i) * π₃ (Ki i) + π₃ (F i))
    (hK : ∀ γ, π₂₃ (K γ) = π₂ (K γ) * π₃ (K γ))
    (c₁₂ : ∀ x y, Commute (π₁ x) (π₂ y)) (c₁₃ : ∀ x y, Commute (π₁ x) (π₃ y))
    (c₂₃ : ∀ x y, Commute (π₂ x) (π₃ y)) (c₁ : ∀ x y, Commute (π₁ x) (π₂₃ y))
    (k₁₂ : IsCartanFactor π₁ π₂ C₁₂) (k₁₃ : IsCartanFactor π₁ π₃ C₁₃)
    (hC₁₂ : ∀ x, Commute (π₃ x) C₁₂) (hC₁₃ : ∀ x, Commute (π₂ x) C₁₃)
    (n₁₂ : IsRootNilpotent π₁ π₂ N w) (n₁₃ : IsRootNilpotent π₁ π₃ N w)
    (n₁₂₃ : IsRootNilpotent π₁ π₂₃ N w)
    {S : Set M} (hS : ∀ v ∈ S, ∀ r, π₁ (rootVectorE D.rootLattice q w r) v = 0)
    (hgen : ∀ W : Submodule k M, S ⊆ W → (∀ i, ∀ v ∈ W, π₁ (F i) v ∈ W) → W = ⊤) :
    pairR π₁ π₂₃ w N (C₁₃ * C₁₂) = pairR π₁ π₃ w N C₁₃ * pairR π₁ π₂ w N C₁₂ := by
  set R₁₃ := pairR π₁ π₃ w N C₁₃
  set R₁₂ := pairR π₁ π₂ w N C₁₂
  have h₁₂ : ∀ i, R₁₂ * _ = _ * R₁₂ := fun i => k₁₂.quasiRMatrix_mul_F hq hD hw c₁₂ n₁₂ i
  have h₁₃ : ∀ i, R₁₃ * _ = _ * R₁₃ := fun i => k₁₃.quasiRMatrix_mul_F hq hD hw c₁₃ n₁₃ i
  have h₁₃K : ∀ γ, Commute R₁₃ _ := fun γ => k₁₃.quasiRMatrix_mul_K hq hD hw c₁₃ (N := N) γ
  have h₁₂₃ := fun i => (IsCartanFactor.comul_right hE hF hK c₁₂ c₂₃ k₁₂ k₁₃ hC₁₂
    hC₁₃).quasiRMatrix_mul_F hq hD hw c₁ n₁₂₃ i
  set P := π₂.range ⊔ π₃.range
  have hP₂ : ∀ x, π₂ x ∈ P := fun x => Algebra.mem_sup_left ⟨x, rfl⟩
  have hP₃ : ∀ x, π₃ x ∈ P := fun x => Algebra.mem_sup_right ⟨x, rfl⟩
  have hP : ∀ y, ∀ p ∈ P, Commute (π₁ y) p := fun y p hp => by
    refine (sup_le ?_ ?_ : P ≤ Subalgebra.centralizer k {π₁ y}) hp (π₁ y) rfl
    · rintro _ ⟨x, rfl⟩ _ rfl
      exact c₁₂ _ _
    · rintro _ ⟨x, rfl⟩ _ rfl
      exact c₁₃ _ _
  refine eq_of_intertwine P S (fun i => π₁ (F i)) (fun i => π₂ (Ki i) * π₃ (Ki i))
    (fun i => π₂₃ (F i)) (fun i => π₂₃ (F i) * π₁ (Ki i) + π₁ (F i))
    (fun i => hP _)
    (fun i => ⟨π₃ (K (-D.rootLattice.root i)) * π₂ (K (-D.rootLattice.root i)),
      mul_mem (hP₃ _) (hP₂ _), ?_⟩)
    (fun i => by rw [hF]; exact add_mem (mul_mem (hP₂ _) (hP₃ _)) (hP₃ _))
    (fun i => ?_) (fun i => ?_) (fun p hp s hs => ?_) hgen
  · rw [mul_assoc, ← mul_assoc (π₃ _), (map_Ki_neg_mul π₃ i).2, one_mul, (map_Ki_neg_mul π₂ i).2]
  · rw [Ki_eq, ← hK, ← (c₁ _ _).eq, ← (c₁ _ _).eq]
    exact h₁₂₃ i
  · set f₁ := π₁ (F i)
    set f₂ := π₂ (F i)
    set f₃ := π₃ (F i)
    set k₁ := π₁ (Ki i)
    set k₂ := π₂ (Ki i)
    set k₃ := π₃ (Ki i)
    have hKK : Commute R₁₃ (k₁ * k₃) := by
      simpa only [k₁, k₃, Ki_eq] using h₁₃K (D.rootLattice.root i)
    have a₃ : ∀ x, Commute R₁₂ (π₃ x) := fun x =>
      commute_pairR (fun y => c₁₃ y x) (fun y => c₂₃ y x) (hC₁₂ x).symm
    have a₂ : ∀ x, Commute R₁₃ (π₂ x) := fun x =>
      commute_pairR (fun y => c₁₂ y x) (fun y => (c₂₃ x y).symm) (hC₁₃ x).symm
    rw [hF]
    calc R₁₃ * R₁₂ * (k₂ * k₃ * f₁ + (f₂ * k₃ + f₃))
        = R₁₃ * R₁₂ * ((f₁ * k₂ + f₂) * k₃ + f₃) := by
          rw [show k₂ * k₃ * f₁ = f₁ * k₂ * k₃ by
            rw [mul_assoc, ← (c₁₃ _ _).eq, ← mul_assoc, ← (c₁₂ _ _).eq]]
          noncomm_ring
      _ = R₁₃ * (R₁₂ * (f₁ * k₂ + f₂) * k₃ + R₁₂ * f₃) := by noncomm_ring
      _ = R₁₃ * ((f₂ * k₁ + f₁) * (R₁₂ * k₃) + R₁₂ * f₃) := by
        rw [h₁₂ i, (c₁₂ (Ki i) (F i)).eq]; noncomm_ring
      _ = (R₁₃ * f₂ * (k₁ * k₃) + R₁₃ * (f₁ * k₃ + f₃)) * R₁₂ := by
        rw [(a₃ _).eq, (a₃ _).eq]; noncomm_ring
      _ = (f₂ * (R₁₃ * (k₁ * k₃)) + (f₃ * k₁ + f₁) * R₁₃) * R₁₂ := by
        rw [(a₂ _).eq, mul_assoc f₂, h₁₃ i, (c₁₃ (Ki i) (F i)).eq]
      _ = ((f₂ * k₃ + f₃) * k₁ + f₁) * (R₁₃ * R₁₂) := by
        rw [hKK.eq, (c₁₃ (Ki i) (Ki i)).eq]; noncomm_ring
  · have hlp : ∀ r, π₁ (rootVectorE D.rootLattice q w r) (p s) = 0 := fun r => by
      rw [← Module.End.mul_apply, (hP _ p hp).eq, Module.End.mul_apply, hS s hs, map_zero]
    have h2 := k₁₂.rootVectorE_apply_eq_zero hq hD hw.1 c₁₂ hlp
    have h13 := k₁₃.rootVectorE_apply_eq_zero hq hD hw.1 c₁₃ h2
    simp only [R₁₃, R₁₂, pairR, Module.End.mul_apply]
    rw [quasiRMatrix_apply_of_highest _ _ _ c₁ hN h13,
      quasiRMatrix_apply_of_highest _ _ _ c₁₂ hN h2,
      quasiRMatrix_apply_of_highest _ _ _ c₁₃ hN h13]

end Canon.QuantumGroup

end
