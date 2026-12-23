import Canon.Subfactor.Witnesses.StepMaps
import Canon.Lemmas.Subfactor.TensorPowerRank

/-!
# Models of the tensor powers of a subfactor of finite index

For a subalgebra `N` of an algebra `M` with a bimodule map `E : M → N` and a finite dual basis
`b`, `bs`, every tensor power `M ⊗_N ⋯ ⊗_N M` has a finite right dual basis over `N`, built by
adding one factor at a time (`Subfactor.TensorPowerSucc.exists_isRightDualBasis_zero`,
`Subfactor.TensorPowerSucc.exists_isRightDualBasis_snoc`); the matrices of left multiplication
pass from `[φ i (a x i')]` to `[E (bs j * φ i (a x i') * b l)]`.

For a subfactor of finite index these matrices are the entries of star-homomorphisms of finite
index into operator matrices (`Subfactor.exists_model_tensorPowerSucc`), so the simple
decomposition of corners gives the main result `Subfactor.isRankedSemisimple_tensorPowerSucc`:
every tensor power is a finite direct sum of simple `N`-`N` bimodules with scalar endomorphisms
and positive right ranks.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

namespace TensorPowerSucc

section Model

variable {E : M →ₗ[ℂ] M} (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n) (hEN : ∀ x, E x ∈ N)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)

/-- The action of `1 ⊗ₜ op n`, for `n` in the subalgebra, is right multiplication by `n`. -/
theorem one_tmul_smul_eq_rmul (k : ℕ) (n : N) (t : TensorPowerSucc N k) :
    ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • t =
      rmul N k n t := by
  rw [sub_tmul_smul, OneMemClass.coe_one, lmul_one]
  rfl

/-- The action of `a ⊗ₜ op 1`, for `a` in the subalgebra, is left multiplication by `a`. -/
theorem tmul_one_smul_eq_lmul (k : ℕ) (a : N) (t : TensorPowerSucc N k) :
    (a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • t = lmul N k a t := by
  rw [sub_tmul_smul, OneMemClass.coe_one, rmul_one]

/-- The coordinate `y ⊗ m ↦ φ y * m` on the tensor power with one more factor, for a right
`N`-linear map `φ` of the tensor power to `N`. -/
noncomputable def coordSnoc {k : ℕ} (φ : TensorPowerSucc N k →+ ↥N)
    (hφ : ∀ (n : N) (y : TensorPowerSucc N k),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) =
        φ y * n) :
    TensorPowerSucc N (k + 1) →ₗ[ℂ] M :=
  coordLift (T := ⊤) (LinearMap.codRestrict ⊤ LinearMap.id fun _ => Submodule.mem_top)
    (φ.comp (⊤ : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)).subtype.toAddMonoidHom)
    (fun n x => hφ n x)

/-- The coordinate of `y ⊗ m`. -/
theorem coordSnoc_snoc {k : ℕ} (φ : TensorPowerSucc N k →+ ↥N)
    (hφ : ∀ (n : N) (y : TensorPowerSucc N k),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) =
        φ y * n) (y : TensorPowerSucc N k) (m : M) :
    coordSnoc φ hφ (snoc N k y m) = (φ y : M) * m :=
  coordLift_snoc _ _ _ y m

/-- The coordinate of `t c` is the coordinate of `t` times `c`. -/
theorem coordSnoc_rmul {k : ℕ} (φ : TensorPowerSucc N k →+ ↥N)
    (hφ : ∀ (n : N) (y : TensorPowerSucc N k),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) =
        φ y * n) (c : M) (t : TensorPowerSucc N (k + 1)) :
    coordSnoc φ hφ (rmul N (k + 1) c t) = coordSnoc φ hφ t * c :=
  coordLift_rmul _ _ _ c t

include hEr hEN hb in
/-- **The step of the models.** A right dual basis `x i`, `φ i` of a tensor power over `N` gives
the right dual basis `x i ⊗ b j`, `y ⊗ m ↦ E (bs j * φ i y * m)` of the tensor power with one
more factor, and the matrix of left multiplication by `a` in it has the entries
`E (bs j * φ i (a x i') * b l)`. -/
theorem exists_isRightDualBasis_snoc {σ : Type*} [Fintype σ] {k : ℕ}
    {x : σ → TensorPowerSucc N k} {φ : σ → TensorPowerSucc N k →+ ↥N}
    (h : IsRightDualBasis (A := ↥N) N le_rfl x φ) :
    ∃ φ' : σ × ι → TensorPowerSucc N (k + 1) →+ ↥N,
      IsRightDualBasis (A := ↥N) N le_rfl (fun p : σ × ι => snoc N k (x p.1) (b p.2)) φ' ∧
      (∀ (p : σ × ι) (y : TensorPowerSucc N k) (m : M),
        ((φ' p (snoc N k y m) : ↥N) : M) = E (bs p.2 * ((φ p.1 y : M) * m))) ∧
      ∀ (a : ↥N) (p q : σ × ι),
        ((φ' p ((a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • snoc N k (x q.1) (b q.2)) : ↥N) : M) =
          E (bs p.2 * ((φ p.1 ((a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x q.1) : ↥N) : M) *
            b q.2) := by
  obtain ⟨h1, h2⟩ := h
  let φ' : σ × ι → TensorPowerSucc N (k + 1) →+ ↥N := fun p =>
    AddMonoidHom.mk' (fun t => (⟨E (bs p.2 * coordSnoc (φ p.1) (h1 p.1) t), hEN _⟩ : ↥N))
      (fun t t' => Subtype.ext (by
        show E (bs p.2 * coordSnoc (φ p.1) (h1 p.1) (t + t')) =
          E (bs p.2 * coordSnoc (φ p.1) (h1 p.1) t) + E (bs p.2 * coordSnoc (φ p.1) (h1 p.1) t')
        rw [map_add, mul_add, map_add]))
  have hφ' : ∀ p t, ((φ' p t : ↥N) : M) = E (bs p.2 * coordSnoc (φ p.1) (h1 p.1) t) :=
    fun _ _ => rfl
  have hsnoc : ∀ (p : σ × ι) (y : TensorPowerSucc N k) (m : M),
      ((φ' p (snoc N k y m) : ↥N) : M) = E (bs p.2 * ((φ p.1 y : M) * m)) := fun p y m => by
    rw [hφ', coordSnoc_snoc]
  have hkey : ∀ t : TensorPowerSucc N (k + 1),
      ∑ i, snoc N k (x i) (coordSnoc (φ i) (h1 i) t) = t := by
    intro t
    induction t using snoc_induction with
    | snoc z m =>
      have h5 : ∀ i : σ, snoc N k (x i) (coordSnoc (φ i) (h1 i) (snoc N k z m)) =
          snoc N k (rmul N k (φ i z : M) (x i)) m := fun i => by
        rw [coordSnoc_snoc, snoc_rmul N k (φ i z).2]
      rw [Finset.sum_congr rfl fun i _ => h5 i, ← LinearMap.sum_apply, ← map_sum]
      have h6 := h2 z
      rw [Finset.sum_congr rfl fun i _ => one_tmul_smul_eq_rmul k (φ i z) (x i)] at h6
      rw [h6]
    | add s t hs ht =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [hs, ht]
  refine ⟨φ', ⟨fun p n t => Subtype.ext ?_, fun t => ?_⟩, hsnoc, fun a p q => ?_⟩
  · rw [hφ', one_tmul_smul_eq_rmul, coordSnoc_rmul, ← mul_assoc, hEr n n.2, Subalgebra.coe_mul,
      hφ']
  · have h3 : ∀ p : σ × ι, ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) (φ' p t)) :
        ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • snoc N k (x p.1) (b p.2) =
        snoc N k (x p.1) (b p.2 * E (bs p.2 * coordSnoc (φ p.1) (h1 p.1) t)) := fun p => by
      rw [one_tmul_smul_eq_rmul, hφ', snoc_mul_right]
    rw [Finset.sum_congr rfl fun p _ => h3 p, Fintype.sum_prod_type]
    have h4 : ∀ i : σ, ∑ j, snoc N k (x i) (b j * E (bs j * coordSnoc (φ i) (h1 i) t)) =
        snoc N k (x i) (coordSnoc (φ i) (h1 i) t) := fun i => by
      rw [← map_sum, hb]
    rw [Finset.sum_congr rfl fun i _ => h4 i, hkey]
  · rw [tmul_one_smul_eq_lmul, ← snoc_lmul, hsnoc, ← tmul_one_smul_eq_lmul, mul_assoc]

include hEr hEN hb in
/-- **The base of the models.** The tensor power with one factor, which is `M`, has the right
dual basis `b j`, `m ↦ E (bs j * m)` over `N`, and the matrix of left multiplication by `a` in it
has the entries `E (bs j * a * b l)`. -/
theorem exists_isRightDualBasis_zero :
    ∃ φ₀ : Unit × ι → TensorPowerSucc N 0 →+ ↥N,
      IsRightDualBasis (A := ↥N) N le_rfl (fun p : Unit × ι => incl N 0 (b p.2)) φ₀ ∧
      ∀ (a : ↥N) (p q : Unit × ι),
        ((φ₀ p ((a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • incl N 0 (b q.2)) : ↥N) : M) =
          E (bs p.2 * (a : M) * b q.2) := by
  let φ₀ : Unit × ι → TensorPowerSucc N 0 →+ ↥N := fun p =>
    AddMonoidHom.mk' (fun t => (⟨E (bs p.2 * zeroEquiv N t), hEN _⟩ : ↥N))
      (fun t t' => Subtype.ext (by
        show E (bs p.2 * zeroEquiv N (t + t')) =
          E (bs p.2 * zeroEquiv N t) + E (bs p.2 * zeroEquiv N t')
        rw [map_add, mul_add, map_add]))
  have hφ₀ : ∀ p t, ((φ₀ p t : ↥N) : M) = E (bs p.2 * zeroEquiv N t) := fun _ _ => rfl
  have hz : ∀ (c : M) (t : TensorPowerSucc N 0), zeroEquiv N (rmul N 0 c t) = zeroEquiv N t * c :=
    fun c t => by rw [rmul_apply, zeroEquiv_tmul_smul, one_mul]
  have hzi : ∀ m : M, zeroEquiv N (incl N 0 m) = m := fun m => by
    rw [← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply]
  refine ⟨φ₀, ⟨fun p n t => Subtype.ext ?_, fun t => ?_⟩, fun a p q => ?_⟩
  · rw [hφ₀, one_tmul_smul_eq_rmul, hz, ← mul_assoc, hEr n n.2, Subalgebra.coe_mul, hφ₀]
  · apply (zeroEquiv N).injective
    rw [map_sum, Fintype.sum_prod_type, Fintype.sum_unique]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hb (zeroEquiv N t))
    rw [one_tmul_smul_eq_rmul, hz, hzi, hφ₀]
  · rw [hφ₀, tmul_one_smul_eq_lmul, lmul_apply, tmul_one_smul_incl, hzi, mul_assoc]

end Model

end TensorPowerSucc


open MatrixAmplification

section Induction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N R : VonNeumannAlgebra H} {B : Type*} [Ring B] [Algebra ℂ B]
  {ψ : B →ₐ[ℂ] (H →L[ℂ] H)} {N' : Subalgebra ℂ B}

/-- **Models of the tensor powers.** For a subfactor of finite index, with its expectation `E₀`
and Pimsner–Popa basis `b₀` on operators and their copies `E`, `b`, `bs` in an algebra `B` that
`ψ` maps to the operators, every tensor power of `B` over `N'` has a finite right dual basis over
`N'` whose matrices of left multiplication are, entry by entry, the values of a star-homomorphism
of finite index of `N` into the operator matrices over `N`. -/
theorem exists_model_tensorPowerSucc (hNf : N.IsFactorB) {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ)
    {E₀ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE₀ : IsExpectation N R E₀)
    (hτE : ∀ x ∈ R, τ (E₀ x) = τ x) {n : ℕ} {b₀ : Fin n → H →L[ℂ] H}
    (hb₀ : IsQuasiBasis R E₀ b₀) {r : ℝ}
    (hbr₀ : ∑ j, b₀ j * star (b₀ j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0)
    {E : B →ₗ[ℂ] B} (hEr : ∀ n ∈ N', ∀ x, E (x * n) = E x * n) (hEN : ∀ x, E x ∈ N')
    (b bs : Fin n → B) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
    (hEψ : ∀ x, ψ (E x) = E₀ (ψ x)) (hbψ : ∀ j, ψ (b j) = b₀ j)
    (hbsψ : ∀ j, ψ (bs j) = star (b₀ j)) (k : ℕ) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Nonempty σ)
      (x : σ → TensorPowerSucc N' k) (φ : σ → TensorPowerSucc N' k →+ ↥N')
      (θ : (H →L[ℂ] H) → (PiLp 2 (fun _ : σ => H) →L[ℂ] PiLp 2 (fun _ : σ => H))),
      IsRightDualBasis (A := ↥N') N' le_rfl x φ ∧ IsFiniteIndexHom N (summand σ H) θ ∧
      ∀ (a : ↥N') (i j : σ),
        entry (summand σ H) i j (θ (ψ a)) = ψ (leftMatrix N' x φ a i j) := by
  have hτN : N.IsTrace τ := hτ.of_le hE₀.le
  have hn : Nonempty (Fin n) := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h0 =>
    card_ne_zero_of_sum_mul_star hbr₀ hr hτ (by rw [h0, Nat.cast_zero]))
  induction k with
  | zero =>
    obtain ⟨φ₀, hφ₀, hleft⟩ := TensorPowerSucc.exists_isRightDualBasis_zero hEr hEN b bs hb
    refine ⟨Unit × Fin n, inferInstance, inferInstance, inferInstance, _, φ₀,
      fun a => stepHom (summand Unit H) (summand (Unit × Fin n) H) E₀ b₀
        (diag (summand Unit H) a), hφ₀,
      (isFiniteIndexHom_diag (isIsometryFamily_summand Unit H) hτN).stepHom hNf hτ hE₀ hτE hb₀
        hbr₀ hr (isIsometryFamily_summand Unit H) (isIsometryFamily_summand _ H), ?_⟩
    intro a p q
    rw [entry_stepHom (isIsometryFamily_summand _ H),
      entry_diag (isIsometryFamily_summand Unit H), if_pos (Subsingleton.elim _ _)]
    show _ = ψ ((φ₀ p ((a ⊗ₜ[ℂ] op (1 : ↥N') : ↥N' ⊗[ℂ] (↥N')ᵐᵒᵖ) •
      TensorPowerSucc.incl N' 0 (b q.2)) : ↥N') : B)
    rw [hleft a p q, hEψ, map_mul, map_mul, hbsψ, hbψ]
  | succ k ih =>
    obtain ⟨σ, _, _, _, x, φ, θ, hxφ, hθ, hmodel⟩ := ih
    obtain ⟨φ', hφ', -, hleft⟩ :=
      TensorPowerSucc.exists_isRightDualBasis_snoc hEr hEN b bs hb hxφ
    refine ⟨σ × Fin n, inferInstance, inferInstance, inferInstance, _, φ',
      fun a => stepHom (summand σ H) (summand (σ × Fin n) H) E₀ b₀ (θ a), hφ',
      hθ.stepHom hNf hτ hE₀ hτE hb₀ hbr₀ hr (isIsometryFamily_summand σ H)
        (isIsometryFamily_summand _ H), ?_⟩
    intro a p q
    rw [entry_stepHom (isIsometryFamily_summand _ H), hmodel a p.1 q.1]
    show _ = ψ ((φ' p ((a ⊗ₜ[ℂ] op (1 : ↥N') : ↥N' ⊗[ℂ] (↥N')ᵐᵒᵖ) •
      TensorPowerSucc.snoc N' k (x q.1) (b q.2)) : ↥N') : B)
    rw [hleft a p q, hEψ, map_mul, map_mul, hbsψ, hbψ]
    rfl

/-- **The tensor powers of a subfactor of finite index are semisimple with ranks.** For a
subfactor `N ≤ R` of finite index, with its trace `τ`, expectation `E₀` and Pimsner–Popa basis
`b₀` with `∑ b b⋆ = r`, and their copies `E`, `b`, `bs`, `tr` in an algebra `B` that `ψ` maps
injectively to the operators, every tensor power `B ⊗_{N'} ⋯ ⊗_{N'} B` is a finite direct sum of
simple `N'`-`N'` sub-bimodules with scalar endomorphisms and positive right ranks over `N'`. -/
theorem isRankedSemisimple_tensorPowerSucc (hNf : N.IsFactorB) {τ : (H →L[ℂ] H) → ℂ}
    (hτ : R.IsTrace τ) {E₀ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE₀ : IsExpectation N R E₀)
    (hτE : ∀ x ∈ R, τ (E₀ x) = τ x) {n : ℕ} {b₀ : Fin n → H →L[ℂ] H}
    (hb₀ : IsQuasiBasis R E₀ b₀) {r : ℝ}
    (hbr₀ : ∑ j, b₀ j * star (b₀ j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0)
    (hψ : Function.Injective ψ) (hN' : ∀ a : B, a ∈ N' ↔ ψ a ∈ N)
    (hsurj : ∀ n ∈ N, ∃ a : B, ψ a = n)
    {E : B →ₗ[ℂ] B} (hEr : ∀ n ∈ N', ∀ x, E (x * n) = E x * n) (hEN : ∀ x, E x ∈ N')
    (b bs : Fin n → B) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
    (hEψ : ∀ x, ψ (E x) = E₀ (ψ x)) (hbψ : ∀ j, ψ (b j) = b₀ j)
    (hbsψ : ∀ j, ψ (bs j) = star (b₀ j)) (tr : B →ₗ[ℂ] ℂ) (htr : ∀ x, tr x = τ (ψ x)) (k : ℕ) :
    IsRankedSemisimple N' le_rfl (TensorPowerSucc.traceRestrict N' tr)
      (TensorPowerSucc N' k) := by
  have hτN : N.IsTrace τ := hτ.of_le hE₀.le
  obtain ⟨σ, _, _, _, x, φ, θ, hxφ, hθ, hmodel⟩ := exists_model_tensorPowerSucc (N' := N')
    hNf hτ hE₀ hτE hb₀ hbr₀ hr hEr hEN b bs hb hEψ hbψ hbsψ k
  obtain ⟨s, p, hp, horth, hsum, hmin, hgen⟩ := hθ.exists_simple_decomposition hNf hτN
  have hf : Function.Injective (ψ.comp N'.val) := fun a c h => Subtype.ext (hψ h)
  have hfN : ∀ T, T ∈ N ↔ ∃ a : ↥N', (ψ.comp N'.val) a = T := by
    intro T
    constructor
    · intro hT
      obtain ⟨a, rfl⟩ := hsurj T hT
      exact ⟨⟨a, (hN' a).2 hT⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (hN' a).1 a.2
  obtain ⟨P, -, hP, h⟩ := exists_simple_submodules_of_ofMatrix hxφ hτN hf hfN
    (isIsometryFamily_summand σ H) (θ := θ)
    (fun a => ext_entry (isIsometryFamily_summand σ H) fun i j => by
      rw [entry_ofMatrix (isIsometryFamily_summand σ H)]
      exact hmodel a i j)
    p hp horth hsum hmin hgen (τ₁ := TensorPowerSucc.traceRestrict N' tr) (fun a => htr a)
  exact isRankedSemisimple_of_iSup P hP h

end Induction

end Subfactor
