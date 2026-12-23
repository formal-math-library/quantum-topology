/-
Tests for the matrix of the minus differential and for the exponents of a class of disks.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.Links2.PlaneBigon
import Canon.Published2.IndexOneDisks.Sanity
import Canon.Published2.MinusMatrix

/-!
# Tests for the matrix of the minus differential

Every class of disks has one exponent, exponents add up when disks are joined, and the exponent of a
bigon at a basepoint in it and at one off it.  The disks that the matrix counts for a monomial are
those with its exponents.  The rows of the matrix are the values of the differential of the library;
the matrix of a meridian and a longitude, and an entry that is not zero.
-/

namespace Published2.MinusMatrix.Sanity

open scoped Manifold
open HeegaardFloer FloerAnalysis

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {a b : Fin d → Set S} {w : Fin l → S}

/-- Property. For basepoints off the curves every class of disks has exactly one exponent. -/
theorem existsUnique_isExponent (hw : ∀ i, w i ∈ offCurves a b) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) : ∃! n, IsExponent a b w φ n := by
  have h (i : Fin l) := CLS.existsUnique_hasClassMultiplicity
    (notMem_of_mem_offCurves (hw i)).1 (notMem_of_mem_offCurves (hw i)).2 φ
  choose n hn hn' using h
  exact ⟨n, fun i m => ⟨hn' i m, fun hm => hm ▸ hn i⟩,
    fun n' h' => funext fun i => hn' i _ ((h' i _).2 rfl)⟩

/-- Property. The exponents of two classes add up when the disks are joined. -/
theorem isExponent_juxtapose (hw : ∀ i, w i ∈ offCurves a b) {x y z : SymmetricProductSpace S d}
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b) (hz : z ∈ torus a ∩ torus b)
    {φ : WhitneyClass (torus a) (torus b) x y} {ψ : WhitneyClass (torus a) (torus b) y z}
    {m n : Fin l → ℤ} (hφ : IsExponent a b w φ m) (hψ : IsExponent a b w ψ n) :
    IsExponent a b w (juxtapose φ ψ) (m + n) := by
  obtain ⟨r, hr, -⟩ := existsUnique_isExponent hw (juxtapose φ ψ)
  convert hr using 1
  exact funext fun i => (hr i _).1 (isClassMultiplicity_juxtapose (hw i) hx hy hz
    ((hφ i _).2 rfl) ((hψ i _).2 rfl))

omit [RiemannSurface S] [Nonempty S] in
/-- Link. The exponent is zero exactly for the classes that avoid the basepoints. -/
theorem isExponent_zero_iff {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) : IsExponent a b w φ 0 ↔ IsWFree a b w φ :=
  Iff.rfl

/-- Link. The classes whose disks are counted by the matrix in the coefficient of the monomial
`U_1^{k_1} ⋯ U_l^{k_l}` are the classes of index one with the exponent `k`. -/
theorem isIndexOneOver_iff {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) (k : Fin l → ℕ) :
    IndexOneDisks.IsIndexOneOver a b w k φ ↔
      IndexOneDisks.IsIndexOne a b φ ∧ IsExponent a b w φ (Nat.cast ∘ k) :=
  Iff.rfl

/-- Link. If finitely many disks of index one leave the generator `x`, then the row of `x` consists
of the coefficients of `∂⁻ x`, which are polynomials. -/
theorem matrix_eq_minusDifferential (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : ↥(torus a ∩ torus b))
    [Finite (Σ y : ↥(torus a ∩ torus b), IndexOneDisks.Disks a b J x.1 y.1)] :
    matrix a b J w x y = (minusDifferential a b w J (Finsupp.single x 1) y : MvPolynomial _ _) := by
  ext k
  rw [MvPolynomial.coeff_coe, IndexOneDisks.Sanity.coeff_minusDifferential]
  rfl

end General

/-- Value. For a meridian and a longitude of the torus the matrix is zero. -/
theorem matrix_meridian_longitude (c c' : Circle)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    {l : ℕ} (w : Fin l → AngleTorus) :
    matrix (TorusModel.meridian c) (TorusModel.longitude c') J w = 0 := by
  ext x y k
  have := IndexOneDisks.Sanity.isEmpty_disksOver_meridian_longitude c c' x y J l w k
  exact (congrArg Nat.cast (Nat.card_of_isEmpty)).trans Nat.cast_zero

open PlaneBigon

/-- Value. The bigon between the real axis and the unit circle has the exponent `1` at a basepoint
in it and the exponent `0` at a basepoint off it. -/
theorem isExponent_bigon :
    IsExponent axis arc ![Complex.I / 2, -(Complex.I / 2)] bigon ![1, 0] := by
  intro i m
  fin_cases i
  · exact isClassMultiplicity_bigon_iff (by norm_num) (by simp) m
  · exact isClassMultiplicity_bigon_iff_of_im_neg (by norm_num) (by simp) m

/-- Value. For the real axis and the unit circle with one basepoint in the bigon, the entry of the
matrix from the one crossing to the other is the variable `U`. -/
theorem matrix_bigon :
    matrix axis arc structurePath (fun _ : Fin 1 => Complex.I / 2) ⟨_, point_mem (Or.inl rfl)⟩
      ⟨_, point_mem (Or.inr rfl)⟩ = MvPowerSeries.X 0 := by
  have hw (m : ℤ) : IsClassMultiplicity axis arc (Complex.I / 2) bigon m ↔ m = 1 :=
    isClassMultiplicity_bigon_iff (by norm_num) (by simp) m
  ext k
  rw [MvPowerSeries.coeff_X]
  split_ifs with hk
  · subst hk
    refine (congrArg Nat.cast (Eq.trans ?_ ncard_unparametrizedModuli_bigon)).trans Nat.cast_one
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_congr (Equiv.ofBijective (fun O => ⟨⟨bigon, isMaslovIndex_iff bigon,
      fun i m => by simpa [Subsingleton.elim i 0] using hw m⟩, O⟩)
      ⟨fun O O' h => ?_, ?_⟩)).symm
    · exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
    · rintro ⟨⟨φ, h, h'⟩, O⟩
      obtain rfl : φ = bigon := eq_bigon_of_mem O.2
      exact ⟨O, rfl⟩
  · refine (congrArg Nat.cast (@Nat.card_of_isEmpty _ ⟨?_⟩)).trans Nat.cast_zero
    rintro ⟨⟨φ, h, h'⟩, O⟩
    obtain rfl : φ = bigon := eq_bigon_of_mem O.2
    refine hk (Finsupp.ext fun i => ?_)
    have h₁ := (hw _).1 ((h' i _).2 rfl)
    obtain rfl := Subsingleton.elim i 0
    simpa using h₁

end Published2.MinusMatrix.Sanity
