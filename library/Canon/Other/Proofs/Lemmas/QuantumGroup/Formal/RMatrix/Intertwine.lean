import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix

/-!
# The quasi-R-matrix with a Cartan factor

For representations `π`, `π'` with commuting images, an element `C` is a Cartan factor when it
moves the images of the generators as the exponential of the invariant form on the weights does.
The product of the quasi-R-matrix of a word of the longest element with a Cartan factor then
carries the comultiplication `E ↦ E ⊗ 1 + K⁻¹ ⊗ E`, `F ↦ F ⊗ K + 1 ⊗ F` to its opposite.

## Main results

* `commute_quasiRMatrix_of_shift`: what shifts with the degree commutes with the quasi-R-matrix.
* `IsCartanFactor.quasiRMatrix_mul_E`, `quasiRMatrix_mul_F`, `quasiRMatrix_mul_K`: the three
  intertwining relations on the generators.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {A : Type*} [Ring A] [Algebra k A]
  {π π' : QuantumGroup D.rootLattice q →ₐ[k] A} {N : ℕ} {w : List I}

/-- A family of elements that shifts by the simple root when it is moved past an `E j` shifts by
the degree when it is moved past the image of the half. -/
lemma mul_posHom_of_shift (φ : QuantumGroup D.rootLattice q →ₐ[k] A) (g : (I →₀ ℤ) → A)
    (h : ∀ j γ, g γ * φ (E j) = φ (E j) * g (γ + single j 1)) {β : I →₀ ℤ} {x : Pos D q}
    (hx : x ∈ Pos.degreePart D q β) (γ : I →₀ ℤ) :
    g γ * φ (posHom D q x) = φ (posHom D q x) * g (γ + β) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction u generalizing γ with
    | nil => simp
    | cons i u ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, posHom_theta, ← mul_assoc, h,
        mul_assoc, ih, ← mul_assoc, Pos.wordDegree_cons, add_assoc]
  | zero => simp
  | add a b _ _ ha hb => simp [mul_add, add_mul, ha, hb]
  | smul c a _ ha => simp [ha]

/-- A family of elements that shifts by a fixed amount when it is moved past an element shifts by
its multiple when it is moved past a power. -/
lemma mul_pow_of_shift (g : (I →₀ ℤ) → A) {a : A} {β : I →₀ ℤ}
    (h : ∀ γ, g γ * a = a * g (γ + β)) :
    ∀ (n : ℕ) (γ : I →₀ ℤ), g γ * a ^ n = a ^ n * g (γ + n • β)
  | 0, γ => by simp
  | n + 1, γ => by
    rw [pow_succ', ← mul_assoc, h, mul_assoc, mul_pow_of_shift g h n, ← mul_assoc, succ_nsmul',
      add_assoc]

/-- An element that is moved past the images of the generators by a degree shift, opposite on the
two halves, commutes with the quasi-R-matrix. -/
theorem commute_quasiRMatrix_of_shift (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hD : D.IsFiniteType)
    (hw : D.IsReducedWord w) (g : (I →₀ ℤ) → A)
    (hE : ∀ j γ, g γ * π (E j) = π (E j) * g (γ + single j 1))
    (hF : ∀ j γ, g γ * π' (F j) = π' (F j) * g (γ - single j 1)) :
    Commute (g 0) (quasiRMatrix π π' N w) := by
  obtain ⟨B⟩ := nonempty_wordBasis (k := k) (q := q) hq hD hw
  choose d _ hd using exists_rootVectorF_eq_smul_flipHom (q := q) hq hD hw
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
  refine Commute.sum_right _ _ _ fun n _ => Commute.smul_right ?_ _
  have h1 : ∀ γ, g γ * π (rootVectorE D.rootLattice q w r) =
      π (rootVectorE D.rootLattice q w r) * g (γ + D.wordRoot w r) := fun γ => by
    rw [← B.posHom_vec]
    exact mul_posHom_of_shift π g hE (B.mem_degree r) γ
  have h2 : ∀ γ, g γ * π' (rootVectorF D.rootLattice q w r) =
      π' (rootVectorF D.rootLattice q w r) * g (γ + -D.wordRoot w r) := fun γ => by
    rw [hd r, map_smul, ← B.posHom_vec, mul_smul_comm, smul_mul_assoc]
    refine congrArg _ ?_
    have := mul_posHom_of_shift (π'.comp (flipHom D.rootLattice q)) (fun δ => g (-δ))
      (fun j δ => by
        rw [AlgHom.comp_apply, flipHom_E, hF]
        congr 2
        abel) (B.mem_degree r) (-γ)
    simpa [add_comm] using this
  rw [Commute, SemiconjBy, map_pow, map_pow, ← mul_assoc, mul_pow_of_shift g h1, mul_assoc,
    mul_pow_of_shift g h2, ← mul_assoc, smul_neg, zero_add, add_neg_cancel]

/-- An element whose commutators with the images of the `E j` and of the `F j` are given by
opposite linear functions of the degree commutes with the quasi-R-matrix: the case of `H ⊗ 1 +
1 ⊗ H`. -/
theorem commute_quasiRMatrix_of_commutator (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hD : D.IsFiniteType) (hw : D.IsReducedWord w) {h : A} (e : I → k)
    (hE : ∀ j, h * π (E j) - π (E j) * h = e j • π (E j))
    (hF : ∀ j, h * π' (F j) - π' (F j) * h = -(e j • π' (F j))) :
    Commute h (quasiRMatrix π π' N w) := by
  let g : (I →₀ ℤ) → A := fun γ => h + algebraMap k A (Finsupp.linearCombination ℤ e γ)
  have key : ∀ (a : A) (c : k), h * a - a * h = c • a → ∀ t : k,
      (h + algebraMap k A t) * a = a * (h + algebraMap k A (t + c)) := fun a c hac t => by
    rw [add_mul, mul_add, ← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def,
      eq_add_of_sub_eq hac, add_smul]
    abel
  simpa [g] using commute_quasiRMatrix_of_shift hq hD hw g
    (fun j γ => by simpa [g, map_add] using key _ _ (hE j) _)
    (fun j γ => by
      simpa [g, sub_eq_add_neg, map_add] using key _ (-e j) (by rw [neg_smul]; exact hF j) _)

/-- The relations between a Cartan factor and the images of the generators: it carries `E ⊗ 1` to
`E ⊗ K`, `F ⊗ 1` to `F ⊗ K⁻¹`, `1 ⊗ E` to `K ⊗ E` and `1 ⊗ F` to `K⁻¹ ⊗ F`, and commutes with
every `K ⊗ 1` and `1 ⊗ K`. -/
structure IsCartanFactor (π π' : QuantumGroup D.rootLattice q →ₐ[k] A) (C : A) : Prop where
  left_E : ∀ j, C * π (E j) = π (E j) * π' (Ki j) * C
  left_F : ∀ j, C * π (F j) = π (F j) * π' (K (-D.rootLattice.root j)) * C
  right_E : ∀ j, C * π' (E j) = π (Ki j) * π' (E j) * C
  right_F : ∀ j, C * π' (F j) = π (K (-D.rootLattice.root j)) * π' (F j) * C
  left_K : ∀ γ, Commute C (π (K γ))
  right_K : ∀ γ, Commute C (π' (K γ))

namespace IsCartanFactor

variable {C : A} (hC : IsCartanFactor π π' C) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
  (hD : D.IsFiniteType)

include hC in
/-- The Cartan factor carries `E ⊗ 1 + K⁻¹ ⊗ E` to `E ⊗ K + 1 ⊗ E`. -/
lemma mul_E (j : I) :
    C * (π (E j) + π (K (-D.rootLattice.root j)) * π' (E j)) =
      (π (E j) * π' (Ki j) + π' (E j)) * C := by
  rw [mul_add, add_mul, hC.left_E, ← mul_assoc C, (hC.left_K _).eq, mul_assoc _ C, hC.right_E,
    ← mul_assoc _ (π (Ki j) * π' (E j)), ← mul_assoc _ (π (Ki j)), ← map_mul, Ki_eq, K_neg_mul_K,
    map_one, one_mul]

include hC in
/-- The Cartan factor carries `F ⊗ K + 1 ⊗ F` to `F ⊗ 1 + K⁻¹ ⊗ F`. -/
lemma mul_F (j : I) :
    C * (π (F j) * π' (Ki j) + π' (F j)) =
      (π (F j) + π (K (-D.rootLattice.root j)) * π' (F j)) * C := by
  rw [mul_add, add_mul, hC.right_F, ← mul_assoc C, hC.left_F, Ki_eq, mul_assoc _ C,
    (hC.right_K _).eq, ← mul_assoc, mul_assoc (π (F j)), ← map_mul, K_neg_mul_K, map_one, mul_one]

include hC hq hD

variable (hw : D.IsLongestWord w) (hc : ∀ x y, Commute (π x) (π' y))
  (hN : IsRootNilpotent π π' N w)

include hw hc hN

/-- `R (E ⊗ 1 + K⁻¹ ⊗ E) = (1 ⊗ E + E ⊗ K⁻¹) R` for the product of the quasi-R-matrix with a
Cartan factor. -/
theorem quasiRMatrix_mul_E (j : I) :
    quasiRMatrix π π' N w * C * (π (E j) + π (K (-D.rootLattice.root j)) * π' (E j)) =
      (π' (E j) + π (E j) * π' (K (-D.rootLattice.root j))) * (quasiRMatrix π π' N w * C) := by
  rw [mul_assoc, hC.mul_E, ← mul_assoc, QuantumGroup.quasiRMatrix_mul_E hq hD hw hc hN,
    add_comm (π' (E j)), mul_assoc]

/-- `R (F ⊗ K + 1 ⊗ F) = (K ⊗ F + F ⊗ 1) R` for the product of the quasi-R-matrix with a Cartan
factor. -/
theorem quasiRMatrix_mul_F (j : I) :
    quasiRMatrix π π' N w * C * (π (F j) * π' (Ki j) + π' (F j)) =
      (π (Ki j) * π' (F j) + π (F j)) * (quasiRMatrix π π' N w * C) := by
  rw [mul_assoc, hC.mul_F, ← mul_assoc, QuantumGroup.quasiRMatrix_mul_F hq hD hw hc hN,
    add_comm (π (Ki j) * π' (F j)), mul_assoc]

omit hN in
/-- The product of the quasi-R-matrix with a Cartan factor commutes with every `K ⊗ K`. -/
theorem quasiRMatrix_mul_K (γ : I →₀ ℤ) :
    Commute (quasiRMatrix π π' N w * C) (π (K γ) * π' (K γ)) := by
  refine Commute.mul_left (Commute.symm ?_) ((hC.left_K γ).mul_right (hC.right_K γ))
  let g : (I →₀ ℤ) → A := fun δ =>
    ((q ^ D.form δ γ : kˣ) : k) • (π (K γ) * π' (K γ))
  have hE : ∀ j δ, g δ * π (E j) = π (E j) * g (δ + single j 1) := fun j δ => by
    simp only [g]
    rw [smul_mul_assoc, mul_assoc, ← (hc _ _).eq, ← mul_assoc, ← map_mul, K_mul_E, map_smul,
      map_mul, smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add, mul_smul_comm,
      mul_assoc, rootLattice_exponent, map_add, LinearMap.add_apply, D.form_comm γ]
  have hF : ∀ j δ, g δ * π' (F j) = π' (F j) * g (δ - single j 1) := fun j δ => by
    simp only [g]
    rw [smul_mul_assoc, mul_assoc, ← map_mul, K_mul_F, map_smul, map_mul, mul_smul_comm,
      smul_smul, ← Units.val_mul, ← zpow_add, mul_smul_comm, ← mul_assoc, (hc _ _).eq,
      mul_assoc, rootLattice_exponent, map_sub, LinearMap.sub_apply, D.form_comm γ,
      sub_eq_add_neg]
  simpa [g] using commute_quasiRMatrix_of_shift hq hD hw.1 g hE hF

end IsCartanFactor

end Canon.QuantumGroup

end
