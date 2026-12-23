import Canon.Subfactor.StandardInvariant
import Canon.Subfactor.Extremal
import Canon.Subfactor.TraceExpectation
import Canon.Subfactor.TraceExpectation.Sanity
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.TowerLeftExpectation
import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.LambdaLattice.Trivial
import Canon.Lemmas.LambdaLattice.CommutingSquares
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Subfactor.JonesTower.Sanity
import Canon.Subfactor.RelativeCommutant.Sanity
import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.Subfactor.JonesTower
import Canon.Lemmas.Subfactor.JonesTowerBasis
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.JonesTowerConjugate
import Canon.Subfactor.Witnesses.JonesTowerAmplification
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Lemmas.Subfactor.TowerVertical
import Canon.Lemmas.Subfactor.TowerMatching
import Canon.Lemmas.Subfactor.TowerRelativeCommutantIso
import Canon.Lemmas.LambdaLattice.Small
import Canon.Subfactor.Witnesses.TwistedCommutant
import Canon.Subfactor.Witnesses.TwistedPermutation
import Canon.Lemmas.LambdaLattice.Torus
import Canon.Subfactor.Witnesses.RelativeCommutantLattice
import Canon.Subfactor.Witnesses.RelativeCommutantTracial
import Canon.Subfactor.Extremal.Sanity
import Canon.Lemmas.LambdaLattice.CommutingSquaresTracial
import Canon.Lemmas.LambdaLattice.CommutingSquaresMap
import Canon.Lemmas.Subfactor.TowerLatticeIso
import Canon.Lemmas.Subfactor.TowerLatticeProperties

/-!
# Tests for the standard invariant

* A standard invariant is a standard λ-lattice of commuting squares, and only inclusions of
  factors of type II₁ of finite index have one; its modulus is the square root of the index.
* The algebra `A 0 1` of the standard invariant is the relative commutant of the inclusion: it
  is trivial when the inclusion is irreducible.
* The vertical expectations of a standard invariant do not depend on the dual bases chosen, and
  each Jones projection of the tower implements them.
* A λ-lattice of commuting squares isomorphic to a standard invariant is one; only the algebras
  and expectations with `i ≤ j`, those of the source, have to be matched; an isomorphism of
  inclusions carries standard invariants to standard invariants.
* For a tracial λ-lattice, the lattice of commuting squares under it is the standard invariant
  of an inclusion exactly when its algebras, Jones projections and trace are those of the
  relative commutants of a Jones tower; the inclusion is then extremal.
* Every inclusion of factors of type II₁ of finite index has a standard invariant, and any two
  are isomorphic; it is the lattice under a tracial λ-lattice exactly when the inclusion is
  extremal, so the subfactor of index `9 / 2` attached to the subinterval of length `1 / 3` has
  a standard invariant and no tracial one.
* The standard invariant of a factor of type II₁ in itself is the trivial λ-lattice.
* The standard invariant of a factor of type II₁ in the `n × n` matrices over it is the tensor
  λ-lattice of modulus `n`.
* The standard invariant of the hyperfinite factor `L(S_∞)` embedded in the `2 × 2` matrices over
  it by `x ↦ diag (x, θ x)`, for an automorphism `θ` no power of which is inner, is the torus
  λ-lattice: the torus-invariant part of the tensor λ-lattice of modulus `2`.
* The standard invariant tells inclusions of the same index apart: the relative commutant of the
  twisted diagonal inclusion is commutative, so the tensor λ-lattice of modulus `2`, the standard
  invariant of the untwisted inclusion, is not a standard invariant of it, and the two inclusions
  are not conjugate.
* Inclusions of infinite index have no standard invariant; the tensor λ-lattice of modulus `2`
  is not the standard invariant of a factor in itself, nor the trivial λ-lattice that of a factor
  in the `2 × 2` matrices over it.
-/

namespace Subfactor

namespace StandardInvariantSanity

open LambdaLattice RelativeCommutantSanity JonesAmplification MatrixAmplification

open scoped TensorProduct ENNReal

universe u v w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {𝔄 𝔅 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-! ### Properties -/

/-- **The standardness asked of a standard invariant is automatic.** A λ-lattice of commuting
squares is a standard invariant of `N ⊆ M` as soon as a star-isomorphism carries its algebras,
Jones projections and expectations to those of the relative commutants of a Jones tower of
`N ⊆ M`: it is then standard, since `(T i)' ∩ T j` commutes with `(T k)' ∩ T l` for `j ≤ k`. -/
theorem isStandardInvariant_iff_exists_isJonesTower {N M : VonNeumannAlgebra H}
    {G : CommutingSquareLattice 𝔄} :
    IsStandardInvariant N M G ↔
      ∃ (B : Type (max u w)) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
        (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
        IsJonesTower N M T e tr ∧
        ∃ φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
          (∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j)) ∧
          (∀ j, (φ (G.e j) : B) = e j) ∧
          (∀ i j (x : G.alg i (j + 1)), ∀ z ∈ T j,
            tr (φ (G.condR i j x) * z) = tr (φ x * z)) ∧
          ∀ i, ∃ (n : ℕ) (a b : Fin n → B), (∀ k, a k ∈ T (i + 1)) ∧ (∀ k, b k ∈ T (i + 1)) ∧
            ∑ k, a k * e (i + 1) * b k = 1 ∧
            ∀ j (x : G.alg i j), (φ (G.condL i j x) : B) = tr (e 1) • ∑ k, a k * φ x * b k := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨B, _, _, _, _, T, e, tr, hT, φ, hφ, -⟩ := h
  exact Tower.isStandard_of_realisation hT.isAlgebraic φ hφ

/-- A standard invariant is a standard λ-lattice: `A i j` commutes with `A k l` for
`i ≤ j ≤ k ≤ l`. -/
theorem isStandard {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    (h : IsStandardInvariant N M G) : G.IsStandard :=
  h.1

/-- Only inclusions of factors of type II₁ of finite index have a standard invariant. -/
theorem isIIOneFactor_and_index_ne_top {N M : VonNeumannAlgebra H}
    {G : CommutingSquareLattice 𝔄} (h : IsStandardInvariant N M G) :
    N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, -⟩ := h
  exact ⟨hT.isIIOneFactor_fst, hT.isIIOneFactor_snd, hT.le, hT.index_ne_top⟩

/-- The modulus of the standard invariant is the square root of the index: `[M : N] = d²`. The
horizontal expectation of the first Jones projection is `d⁻²` in the λ-lattice and the inverse
of the index in the tower. -/
theorem jonesIndex_eq {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    (h : IsStandardInvariant N M G) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (G.modulus ^ 2) := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, -, hφe, hφR, -⟩ := h
  have he : G.e 1 ∈ G.alg 0 2 := G.e_mem 1 le_rfl
  have h1 := hφR 0 1 ⟨G.e 1, he⟩ 1 (one_mem _)
  rw [mul_one, mul_one, G.condR_e 0 1 le_rfl ⟨G.e 1, he⟩ rfl, map_smul, map_one, hφe 1] at h1
  have h2 : tr (e 1) = ((G.modulus : ℂ)⁻¹ ^ 2) := by
    rw [← h1]
    show tr (((G.modulus : ℂ)⁻¹ ^ 2) • (1 : B)) = _
    rw [map_smul, hT.isAlgebraic.tr_one, smul_eq_mul, mul_one]
  have h3 : (tr (e 1)).re = (G.modulus⁻¹) ^ 2 := by
    rw [h2, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hT.jonesIndex_eq, h3, inv_pow, inv_inv]

/-- The algebra `A 0 1` of the standard invariant is the relative commutant `N' ∩ M`: if the
inclusion is irreducible, it consists of the scalars. -/
theorem alg_zero_one_eq_bot {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    (h : IsStandardInvariant N M G)
    (hNM : relativeCommutant N.toStarSubalgebra M.toStarSubalgebra = ⊥) : G.alg 0 1 = ⊥ := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, hφ, -⟩ := h
  obtain ⟨ι, hι, -⟩ := hT.exists_equiv
  have hle := hT.le
  refine le_antisymm (fun x hx => ?_) bot_le
  have hx' := (mem_relativeCommutant_iff _ _ _).1 ((hφ 0 1 x).1 hx)
  obtain ⟨m, hm⟩ := ι.surjective ⟨(φ x : B), hx'.1⟩
  have hm' : (ι m : B) = φ x := congrArg Subtype.val hm
  have h1 : (m : H →L[ℂ] H) ∈ relativeCommutant N.toStarSubalgebra M.toStarSubalgebra := by
    rw [mem_relativeCommutant_iff]
    refine ⟨m.2, fun s hs => ?_⟩
    have h2 : (ι ⟨s, hle hs⟩ : B) ∈ T 0 := (hι ⟨s, hle hs⟩).2 hs
    have h3 := hx'.2 _ h2
    rw [← hm'] at h3
    have h4 : ι (⟨s, hle hs⟩ * m) = ι (m * ⟨s, hle hs⟩) := by
      apply Subtype.ext
      rw [map_mul, map_mul]
      exact h3
    exact congrArg Subtype.val (ι.injective h4)
  rw [hNM, StarSubalgebra.mem_bot] at h1
  obtain ⟨c, hc⟩ := h1
  have h5 : m = c • (1 : M.toStarSubalgebra) := by
    apply Subtype.ext
    rw [← hc, Algebra.algebraMap_eq_smul_one]
    rfl
  have h6 : φ x = φ (c • (1 : 𝔄)) := by
    apply Subtype.ext
    rw [← hm', h5, map_smul, map_one, map_smul, map_one]
    rfl
  rw [StarSubalgebra.mem_bot]
  refine ⟨c, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact (φ.injective h6).symm

/-! ### The expectations -/

/-- The horizontal expectations of a standard invariant are the trace-preserving conditional
expectations of the higher relative commutants: in a Jones tower that realises the standard
invariant, `G.condR i j` goes to the conditional expectation of `(T i)' ∩ T (j + 1)` onto
`(T i)' ∩ T j` that preserves the trace of the tower. -/
theorem exists_isJonesTower_condR {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    (h : IsStandardInvariant N M G) :
    ∃ (B : Type (max u w)) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧
      ∃ φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
        ∀ (i j : ℕ) (E : B → B),
          IsTraceExpectation tr (relativeCommutant (T i) (T j))
            (relativeCommutant (T i) (T (j + 1))) E →
          ∀ x : G.alg i (j + 1), (φ (G.condR i j x) : B) = E (φ x) := by
  obtain ⟨-, B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ, -, hφR, -⟩ := h
  refine ⟨B, i1, i2, i3, i4, T, e, tr, hT, φ, fun i j E hE x => ?_⟩
  have hx := hE.apply_mem _ ((hφ i (j + 1) x).1 x.2)
  have hy : (φ (G.condR i j x) : B) ∈ relativeCommutant (T i) (T j) :=
    (hφ i j _).1 (G.condR i j x).2
  refine sub_eq_zero.1 (hE.eq_zero_of_tr_mul (sub_mem hy hx.1) fun z hz => ?_)
  rw [mul_sub, map_sub, hx.2 z hz, hE.tr_mul_comm z (hE.le hz) _ (hE.le hy),
    hφR i j x z (relativeCommutant_le _ _ hz),
    hE.tr_mul_comm _ ((hφ i (j + 1) x).1 x.2) z (hE.le hz), sub_self]

/-- The vertical expectations of a standard invariant do not depend on the dual bases: in a
Jones tower that realises the standard invariant, `G.condL i j x` goes to
`τ • ∑ k, a k * x * b k` for every pair of dual bases `a`, `b` of `T (i + 1)` over `T i`. -/
theorem exists_isJonesTower_condL {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    (h : IsStandardInvariant N M G) :
    ∃ (B : Type (max u w)) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧
      ∃ φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
        ∀ (i n : ℕ) (a b : Fin n → B), (∀ k, a k ∈ T (i + 1)) → (∀ k, b k ∈ T (i + 1)) →
          ∑ k, a k * e (i + 1) * b k = 1 → ∀ j (x : G.alg i j),
            (φ (G.condL i j x) : B) = tr (e 1) • ∑ k, a k * φ x * b k := by
  obtain ⟨-, B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ, -, -, hφL⟩ := h
  refine ⟨B, i1, i2, i3, i4, T, e, tr, hT, φ, fun i n a b ha hb hab j x => ?_⟩
  obtain ⟨n₀, a₀, b₀, ha₀, hb₀, hab₀, hL⟩ := hφL i
  have hc := ((mem_relativeCommutant_iff _ _ _).1 ((hφ i j x).1 x.2)).2
  rw [hL j x, ← Tower.lexp_apply hT.isAlgebraic ⟨ha₀, hb₀, hab₀⟩ hc,
    Tower.lexp_apply hT.isAlgebraic ⟨ha, hb, hab⟩ hc]

/-- The Jones projections of the tower implement the vertical expectations of a standard
invariant in every row, also where the λ-lattice does not ask for it: in a Jones tower that
realises the standard invariant, `e (i + 1) * x * e (i + 1) = G.condL (i + 1) j x * e (i + 1)`
for `x` in `A (i + 1) j`, whatever `j`. -/
theorem exists_isJonesTower_e_mul_mul_e {N M : VonNeumannAlgebra H}
    {G : CommutingSquareLattice 𝔄} (h : IsStandardInvariant N M G) :
    ∃ (B : Type (max u w)) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧
      ∃ φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
        ∀ (i j : ℕ) (x : G.alg (i + 1) j),
          e (i + 1) * (φ x : B) * e (i + 1) = (φ (G.condL (i + 1) j x) : B) * e (i + 1) := by
  obtain ⟨-, B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ, -, -, hφL⟩ := h
  refine ⟨B, i1, i2, i3, i4, T, e, tr, hT, φ, fun i j x => ?_⟩
  obtain ⟨n₀, a₀, b₀, ha₀, hb₀, hab₀, hL⟩ := hφL (i + 1)
  have hc := ((mem_relativeCommutant_iff _ _ _).1 ((hφ (i + 1) j x).1 x.2)).2
  rw [hL j x, ← Tower.lexp_apply hT.isAlgebraic ⟨ha₀, hb₀, hab₀⟩ hc]
  exact Tower.e_mul_mul_e_eq_lexp hT.isAlgebraic hc

/-- For an extremal inclusion the vertical expectations of the first row of the standard
invariant preserve the trace as well: in a Jones tower that realises the standard invariant,
`G.condL 0 j` goes to the conditional expectation of `(T 0)' ∩ T j` onto `(T 1)' ∩ T j` that
preserves the trace of the tower. -/
theorem exists_isJonesTower_condL_of_isExtremal {N M : VonNeumannAlgebra H}
    {G : CommutingSquareLattice 𝔄} (h : IsStandardInvariant N M G) (hext : IsExtremal N M) :
    ∃ (B : Type (max u w)) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧
      ∃ φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
        ∀ (j : ℕ) (E : B → B),
          IsTraceExpectation tr (relativeCommutant (T 1) (T j))
            (relativeCommutant (T 0) (T j)) E →
          ∀ x : G.alg 0 j, (φ (G.condL 0 j x) : B) = E (φ x) := by
  obtain ⟨-, B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ, -, -, hφL⟩ := h
  refine ⟨B, i1, i2, i3, i4, T, e, tr, hT, φ, fun j E hE x => ?_⟩
  obtain ⟨n₀, a₀, b₀, ha₀, hb₀, hab₀, hL⟩ := hφL 0
  obtain ⟨n, a, b, hab, hab'⟩ := Tower.exists_isBasisPair_of_isExtremal hT hext
  have hx := (hφ 0 j x).1 x.2
  have hc := ((mem_relativeCommutant_iff _ _ _).1 hx).2
  have hE' := Tower.isTraceExpectation_sum_mul_mul hT.isAlgebraic hab hab'
    (Tower.exists_eq_smul_one_of_mem_relativeCommutant_zero hT) j
  rw [hL j x, ← Tower.lexp_apply hT.isAlgebraic ⟨ha₀, hb₀, hab₀⟩ hc,
    Tower.lexp_apply hT.isAlgebraic ⟨hab.1, hab.2.1, hab.2.2⟩ hc]
  exact hE'.apply_eq_apply hE hx

/-! ### Invariance -/

/-- A λ-lattice of commuting squares isomorphic to a standard invariant of an inclusion is a
standard invariant of that inclusion. -/
theorem of_isomorphic {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    {G' : CommutingSquareLattice 𝔅} (h : IsStandardInvariant N M G) (hG : G.Isomorphic G') :
    IsStandardInvariant N M G' := by
  obtain ⟨-, B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ, hφe, hφR, hφL⟩ := h
  obtain ⟨ψ, hψ, hψe, hψR, hψL⟩ := hG
  have hmem : ∀ i j (x : 𝔅), x ∈ G'.alg i j → ψ.symm x ∈ G.alg i j := fun i j x hx => by
    rw [hψ i j, StarAlgEquiv.apply_symm_apply]
    exact hx
  refine isStandardInvariant_iff_exists_isJonesTower.2
    ⟨B, i1, i2, i3, i4, T, e, tr, hT, ψ.symm.trans φ, ?_, ?_, ?_, ?_⟩
  · intro i j x
    have h1 := hψ i j (ψ.symm x)
    rw [StarAlgEquiv.apply_symm_apply] at h1
    rw [← h1]
    exact hφ i j (ψ.symm x)
  · intro j
    have h1 : ψ.symm (G'.e j) = G.e j := by
      rw [StarAlgEquiv.symm_apply_eq, hψe j]
    rw [StarAlgEquiv.trans_apply, h1]
    exact hφe j
  · intro i j x z hz
    have h1 := hψR i j ⟨ψ.symm x, hmem i (j + 1) x x.2⟩ x (ψ.apply_symm_apply x)
    have h2 : ψ.symm (G'.condR i j x) = G.condR i j ⟨ψ.symm x, hmem i (j + 1) x x.2⟩ := by
      rw [StarAlgEquiv.symm_apply_eq, h1]
    rw [StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply, h2]
    exact hφR i j ⟨ψ.symm x, hmem i (j + 1) x x.2⟩ z hz
  · intro i
    obtain ⟨n, a, b, ha, hb, hab, hL⟩ := hφL i
    refine ⟨n, a, b, ha, hb, hab, fun j x => ?_⟩
    have h1 := hψL i j ⟨ψ.symm x, hmem i j x x.2⟩ x (ψ.apply_symm_apply x)
    have h2 : ψ.symm (G'.condL i j x) = G.condL i j ⟨ψ.symm x, hmem i j x x.2⟩ := by
      rw [StarAlgEquiv.symm_apply_eq, h1]
    rw [StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply, h2]
    exact hL j ⟨ψ.symm x, hmem i j x x.2⟩

/-- Only the algebras and the expectations with `i ≤ j` have to be matched, as in the source:
for `j < i` both `G.alg i j` and `(T i)' ∩ T j` are the scalars, which the expectations of `G`
and of the tower fix. -/
theorem of_forall_le {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    {B : Type (max u w)} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} (hT : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j, i ≤ j → ∀ x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφe : ∀ j, (φ (G.e j) : B) = e j)
    (hφR : ∀ i j, i ≤ j → ∀ x : G.alg i (j + 1), ∀ z ∈ T j,
      tr (φ (G.condR i j x) * z) = tr (φ x * z))
    (hφL : ∀ i, ∃ (n : ℕ) (a b : Fin n → B), (∀ k, a k ∈ T (i + 1)) ∧ (∀ k, b k ∈ T (i + 1)) ∧
      ∑ k, a k * e (i + 1) * b k = 1 ∧
      ∀ j, i + 1 ≤ j → ∀ x : G.alg i j,
        (φ (G.condL i j x) : B) = tr (e 1) • ∑ k, a k * φ x * b k) :
    IsStandardInvariant N M G := by
  have hbot : ∀ i j, j ≤ i → ∀ x ∈ G.alg i j, ∃ c : ℂ, x = c • (1 : 𝔄) := fun i j hji x hx => by
    rw [G.alg_eq_bot i j hji, StarSubalgebra.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  refine isStandardInvariant_iff_exists_isJonesTower.2
    ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, T, e, tr, hT, φ,
    fun i j x => ?_, hφe, fun i j x z hz => ?_, fun i => ?_⟩
  · rcases le_or_gt i j with hij | hji
    · exact hφ i j hij x
    · rw [G.alg_eq_bot i j hji.le]
      constructor
      · intro hx
        rw [StarSubalgebra.mem_bot] at hx
        obtain ⟨c, rfl⟩ := hx
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
        exact Subalgebra.smul_mem _ (one_mem _) c
      · intro hx
        have h1 : (φ x : B) ∈ relativeCommutant (T i) (T i) :=
          relativeCommutant_mono le_rfl (hT.isAlgebraic.mono_le hji.le) hx
        have h2 := (hφ i i le_rfl x).2 h1
        rwa [G.alg_eq_bot i i le_rfl] at h2
  · rcases le_or_gt i j with hij | hji
    · exact hφR i j hij x z hz
    · obtain ⟨c, hc⟩ := hbot i (j + 1) hji x x.2
      have hx0 : (x : 𝔄) ∈ G.alg i j := by
        rw [hc]
        exact (G.alg i j).smul_mem (one_mem _) c
      rw [G.condR_of_mem i j x hx0]
  · obtain ⟨n, a, b, ha, hb, hab, hL⟩ := hφL i
    refine ⟨n, a, b, ha, hb, hab, fun j x => ?_⟩
    rcases Nat.lt_or_ge i j with hij | hji
    · exact hL j hij x
    · obtain ⟨c, hc⟩ := hbot i j hji x x.2
      have hx1 : (x : 𝔄) ∈ G.alg (i + 1) j := by
        rw [hc]
        exact (G.alg (i + 1) j).smul_mem (one_mem _) c
      have h1 : ∀ s ∈ T i, s * (φ x : B) = (φ x : B) * s := fun s _ => by
        rw [hc, map_smul, map_one]
        show s * (c • (1 : B)) = c • (1 : B) * s
        rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      have h2 : ∀ s ∈ T (i + 1), s * (φ x : B) = (φ x : B) * s := fun s _ => by
        rw [hc, map_smul, map_one]
        show s * (c • (1 : B)) = c • (1 : B) * s
        rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      rw [G.condL_of_mem i j x hx1, ← Tower.lexp_apply hT.isAlgebraic ⟨ha, hb, hab⟩ h1,
        Tower.lexp_of_comm hT.isAlgebraic h2]

/-- The standard invariant is an invariant of the inclusion: if a star-isomorphism of `M` onto
`Q` carries `N` onto `P`, where `P ⊆ Q` are factors of type II₁ of finite index, then every
standard invariant of `N ⊆ M` is one of `P ⊆ Q`. Nothing is asked of the isomorphism about the
traces. -/
theorem of_conjugate {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    {G : CommutingSquareLattice 𝔄} (hP : P.IsIIOneFactor) (hQ : Q.IsIIOneFactor) (hPQ : P ≤ Q)
    (hidx : VonNeumannAlgebra.jonesIndex P Q ≠ ⊤)
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (hθ : ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N)
    (h : IsStandardInvariant N M G) : IsStandardInvariant P Q G := by
  obtain ⟨hs, B, i1, i2, i3, i4, T, e, tr, hT, hφ⟩ := h
  exact ⟨hs, B, i1, i2, i3, i4, T, e, tr, hT.of_starAlgEquiv hP hQ hPQ hidx θ hθ, hφ⟩

/-! ### Existence -/

/-- **The lattice of relative commutants of a Jones tower of `N ⊆ M` is the standard invariant
of `N ⊆ M`.** -/
theorem isStandardInvariant_lattice {N M : VonNeumannAlgebra H} {B : Type (max u w)} [Ring B]
    [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (hJ : IsJonesTower N M T e tr) :
    IsStandardInvariant N M (Tower.lattice hJ) :=
  ⟨Tower.lattice_isStandard hJ, B, inferInstance, inferInstance, inferInstance, inferInstance,
    T, e, tr, hJ, StarAlgEquiv.refl ℂ _, fun _ _ _ => Iff.rfl, fun _ => rfl,
    fun i j x _ hz => Tower.tr_lattice_condR_mul hJ i j x hz, fun i => by
      obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPairAt hJ.isAlgebraic i
      exact ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j x => Tower.lattice_condL hJ hab j x⟩⟩

/-- A λ-lattice of commuting squares isomorphic to the lattice of relative commutants of a Jones
tower of `N ⊆ M` is a standard invariant of `N ⊆ M`; the unions may lie in different
universes. -/
theorem of_isomorphic_lattice {𝔅' : Type v} [Ring 𝔅'] [StarRing 𝔅'] [Algebra ℂ 𝔅']
    [StarModule ℂ 𝔅'] {N M : VonNeumannAlgebra H} {B : Type (max v w)} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hJ : IsJonesTower N M T e tr) {G : CommutingSquareLattice 𝔅'}
    (hG : G.Isomorphic (Tower.lattice hJ)) : IsStandardInvariant N M G := by
  have hs := hG.isStandard (Tower.lattice_isStandard hJ)
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := hG
  refine ⟨hs, B, inferInstance, inferInstance, inferInstance, inferInstance, T, e, tr, hJ, φ,
    fun i j x => h₁ i j x, fun j => congrArg Subtype.val (h₂ j), fun i j x z hz => ?_,
    fun i => ?_⟩
  · rw [h₃ i j x ⟨φ x, (h₁ i (j + 1) x).1 x.2⟩ rfl]
    exact Tower.tr_lattice_condR_mul hJ i j _ hz
  · obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPairAt hJ.isAlgebraic i
    refine ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j x => ?_⟩
    rw [h₄ i j x ⟨φ x, (h₁ i j x).1 x.2⟩ rfl]
    exact Tower.lattice_condL hJ hab j _

/-- **Every inclusion of factors of type II₁ of finite index has a standard invariant**, a
standard λ-lattice of commuting squares whose modulus is the square root of the index; no
extremality is needed. -/
theorem exists_isStandardInvariant {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (𝔄 : Type u) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G ∧ G.IsStandard ∧
        VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (G.modulus ^ 2) := by
  obtain ⟨B, _, _, _, _, T, e, tr, hJ⟩ := exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM h
  exact ⟨_, _, _, _, _, Tower.lattice hJ, isStandardInvariant_lattice hJ,
    Tower.lattice_isStandard hJ, Tower.lattice_modulus_sq hJ⟩

/-! ### Tracial λ-lattices -/

/-- **For a tracial λ-lattice the standard invariant is a matter of algebras, Jones projections
and trace.** The λ-lattice of commuting squares under a tracial λ-lattice `G` is the standard
invariant of `N ⊆ M` exactly when a star-isomorphism carries the algebras, the Jones
projections and the trace of `G` to the relative commutants, the Jones projections and the
trace of a Jones tower of `N ⊆ M`: the expectations of `G`, which preserve its trace, are then
those of the tower. -/
theorem isStandardInvariant_toCommutingSquareLattice_iff {N M : VonNeumannAlgebra H}
    {G : LambdaLattice 𝔄} :
    IsStandardInvariant N M G.toCommutingSquareLattice ↔
      ∃ (B : Type (max u w)) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
        (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
        IsJonesTower N M T e tr ∧
        ∃ φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
          (∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j)) ∧
          (∀ j, (φ (G.e j) : B) = e j) ∧ ∀ x, G.tr x = tr (φ x) := by
  constructor
  · rintro ⟨-, B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ, hφe, hφR, -⟩
    exact ⟨B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ, hφe,
      Tower.tr_eq_of_realises_toCommutingSquareLattice hT φ hφR⟩
  · rintro ⟨B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ, hφe, hφtr⟩
    exact isStandardInvariant_iff_exists_isJonesTower.2 ⟨B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ,
      hφe,
      Tower.realises_toCommutingSquareLattice_of_matching hT φ hφ hφe hφtr⟩

/-- The conditional expectations of a tracial standard invariant are those of the tower: in a
Jones tower that realises it, `G.cond i j x` goes to the element of `(T i)' ∩ T j` that has the
same traces against `(T i)' ∩ T j` as the image of `x`. -/
theorem exists_isJonesTower_cond {N M : VonNeumannAlgebra H} {G : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M G.toCommutingSquareLattice) :
    ∃ (B : Type (max u w)) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧
      ∃ φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
        ∀ i j x, (φ (G.cond i j x) : B) ∈ relativeCommutant (T i) (T j) ∧
          ∀ y ∈ relativeCommutant (T i) (T j),
            tr ((φ (G.cond i j x) : B) * y) = tr ((φ x : B) * y) := by
  obtain ⟨B, i1, i2, i3, i4, T, e, tr, hT, φ, hφ, -, hφtr⟩ :=
    isStandardInvariant_toCommutingSquareLattice_iff.1 h
  refine ⟨B, i1, i2, i3, i4, T, e, tr, hT, φ, fun i j x =>
    ⟨(hφ i j _).1 (G.cond_mem i j x), fun y hy => ?_⟩⟩
  have hV : y ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) :=
    le_iSup (fun j => relativeCommutant (T 0) (T j)) j
      (relativeCommutant_mono (hT.isAlgebraic.mono_le (Nat.zero_le i)) le_rfl hy)
  have ha : φ.symm ⟨y, hV⟩ ∈ G.alg i j := by
    rw [hφ i j, φ.apply_symm_apply]
    exact hy
  have h1 := G.tr_cond_mul i j x _ ha
  rw [hφtr, hφtr, map_mul, map_mul, φ.apply_symm_apply] at h1
  exact h1

/-- **An inclusion whose standard invariant is a tracial λ-lattice is extremal.** The law
`cond_e'` of a tracial λ-lattice, read in the Jones tower, says that the trace of the commutant
of `N` and the trace of `M` agree on `N' ∩ M`. -/
theorem isExtremal {N M : VonNeumannAlgebra H} {G : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M G.toCommutingSquareLattice) : IsExtremal N M := by
  obtain ⟨B, _, _, _, _, T, e, tr, hT, φ, hφ, hφe, hφtr⟩ :=
    isStandardInvariant_toCommutingSquareLattice_iff.1 h
  exact Tower.isExtremal_of_matching hT φ hφ hφe hφtr

/-- In every Jones tower of an inclusion whose standard invariant is a tracial λ-lattice, the
first Jones projection and the relative commutant `(T 1)' ∩ T 2` are independent for the trace:
`tr (e 1 * y) = tr (e 1) * tr y` for `y` in `(T 1)' ∩ T 2`. A tracial λ-lattice asks this of its
algebra `A 1 2` (the law `cond_e'`); for the Jones tower it is a condition on the inclusion. -/
theorem tr_e_one_mul_eq {N M : VonNeumannAlgebra H} {G : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M G.toCommutingSquareLattice) {B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (hJ : IsJonesTower N M T e tr) {y : B} (hy : y ∈ relativeCommutant (T 1) (T 2)) :
    tr (e 1 * y) = tr (e 1) * tr y := by
  obtain ⟨B₀, _, _, _, _, T₀, e₀, tr₀, hJ₀, φ, hφ, hφe, hφtr⟩ :=
    isStandardInvariant_toCommutingSquareLattice_iff.1 h
  obtain ⟨Θ, hΘe, hΘT, hΘtr⟩ := JonesTowerSanity.exists_starAlgEquiv_of_isJonesTower hJ hJ₀ 1
  obtain ⟨hy2, hyc⟩ := (mem_relativeCommutant_iff _ _ _).1 hy
  have he2 : e 1 ∈ T 2 := hJ.isAlgebraic.e_mem 0
  have hΘe1 : (Θ ⟨e 1, he2⟩ : B₀) = e₀ 1 := hΘe 0 Nat.zero_lt_one he2
  -- the image of `y` lies in the relative commutant of the tower of the standard invariant
  have hy₀ : (Θ ⟨y, hy2⟩ : B₀) ∈ relativeCommutant (T₀ 1) (T₀ 2) := by
    rw [mem_relativeCommutant_iff]
    refine ⟨(Θ ⟨y, hy2⟩).2, fun s' hs' => ?_⟩
    have hs2 : s' ∈ T₀ 2 := hJ₀.isAlgebraic.mono 1 hs'
    have hs : ((Θ.symm ⟨s', hs2⟩ : T 2) : B) ∈ T 1 := by
      rw [← hΘT 1 (by omega), Θ.apply_symm_apply]
      exact hs'
    have h1 : Θ.symm ⟨s', hs2⟩ * ⟨y, hy2⟩ = ⟨y, hy2⟩ * Θ.symm ⟨s', hs2⟩ :=
      Subtype.ext (hyc _ hs)
    have h2 := congrArg Θ h1
    rw [map_mul, map_mul, Θ.apply_symm_apply] at h2
    exact congrArg (fun z : T₀ 2 => (z : B₀)) h2
  have h3 := Tower.tr_e_one_mul_eq_of_matching hJ₀ φ hφ hφe hφtr hy₀
  -- back to the given tower
  have h4 := hΘtr (⟨e 1, he2⟩ * ⟨y, hy2⟩)
  rw [map_mul] at h4
  have h5 : tr₀ ((Θ ⟨e 1, he2⟩ : B₀) * (Θ ⟨y, hy2⟩ : B₀)) = tr (e 1 * y) := h4
  rw [← h5, hΘe1, h3, ← hΘe1, hΘtr, hΘtr]

/-! ### A factor in itself -/

/-- The standard invariant of a factor of type II₁ in itself is the trivial λ-lattice: the tower
is constant, the Jones projections are `1`, and every relative commutant is the centre. -/
theorem isStandardInvariant_trivial {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    IsStandardInvariant M M LambdaLattice.trivial.toCommutingSquareLattice := by
  obtain ⟨tr, hJ⟩ := JonesTowerSanity.isJonesTower_self hM
  have htrc : ∀ c : ℂ, tr (algebraMap ℂ (H →L[ℂ] H) c) = c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hJ.isAlgebraic.tr_one, smul_eq_mul, mul_one]
  have hmem : ∀ c : ℂ, algebraMap ℂ (H →L[ℂ] H) c ∈
      relativeCommutant M.toStarSubalgebra M.toStarSubalgebra := fun c =>
    (mem_relativeCommutant_iff _ _ _).2
      ⟨algebraMap_mem _ c, fun s _ => (Algebra.commutes c s).symm⟩
  have hbot : ∀ y ∈ (⨆ _ : ℕ, relativeCommutant M.toStarSubalgebra M.toStarSubalgebra :
      StarSubalgebra ℂ (H →L[ℂ] H)), ∃ c : ℂ, y = algebraMap ℂ (H →L[ℂ] H) c := by
    intro y hy
    rw [iSup_const] at hy
    obtain ⟨hyM, hyc⟩ := (mem_relativeCommutant_iff _ _ _).1 hy
    obtain ⟨c, hc⟩ := hM.1 y hyM (VonNeumannAlgebra.mem_commutant_iff.2 fun g hg => hyc g hg)
    exact ⟨c, by rw [hc, Algebra.algebraMap_eq_smul_one]⟩
  refine isStandardInvariant_toCommutingSquareLattice_iff.2
    ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ => M.toStarSubalgebra, fun k => if k = 0 then 0 else 1, tr, hJ, ?_⟩
  refine ⟨{ toFun := fun c => ⟨algebraMap ℂ (H →L[ℂ] H) c, le_iSup (fun _ : ℕ =>
              relativeCommutant M.toStarSubalgebra M.toStarSubalgebra) 0 (hmem c)⟩
            invFun := fun y => tr y
            left_inv := fun c => htrc c
            right_inv := fun y => Subtype.ext <| by
              obtain ⟨c, hy⟩ := hbot y y.2
              show algebraMap ℂ (H →L[ℂ] H) (tr (y : H →L[ℂ] H)) = y
              rw [hy, htrc]
            map_mul' := fun x y => Subtype.ext (map_mul (algebraMap ℂ (H →L[ℂ] H)) x y)
            map_add' := fun x y => Subtype.ext (map_add (algebraMap ℂ (H →L[ℂ] H)) x y)
            map_star' := fun x => Subtype.ext <| by
              show algebraMap ℂ (H →L[ℂ] H) (star x) = star (algebraMap ℂ (H →L[ℂ] H) x)
              rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul,
                star_one]
            map_smul' := fun c x => Subtype.ext <| by
              show algebraMap ℂ (H →L[ℂ] H) (c • x) = c • algebraMap ℂ (H →L[ℂ] H) x
              rw [smul_eq_mul, map_mul, Algebra.algebraMap_eq_smul_one c, smul_mul_assoc,
                one_mul] }, fun i j x => ?_, fun j => ?_, fun x => (htrc x).symm⟩
  · exact ⟨fun _ => hmem x, fun _ => StarSubalgebra.mem_bot.2 ⟨x, rfl⟩⟩
  · show algebraMap ℂ (H →L[ℂ] H) (if j = 0 then 0 else 1) = if j = 0 then 0 else 1
    split_ifs
    · exact map_zero _
    · exact map_one _

/-- A closed instance: the trivial λ-lattice is the standard invariant of the group von Neumann
algebra of the group of all permutations of the natural numbers in itself. -/
theorem isStandardInvariant_trivial_groupVN :
    IsStandardInvariant (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
      LambdaLattice.trivial.toCommutingSquareLattice :=
  isStandardInvariant_trivial GroupVonNeumann.isIIOneFactor_groupVN_perm_nat

/-! ### A factor in the matrices over it -/

section Amplified

variable {n : ℕ} [NeZero n] {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {φ : A →ₗ[ℂ] ℂ}

omit [NeZero n] [StarRing A] [StarModule ℂ A] in
/-- The map `m ↦ m ⊗ 1` is injective when `A` has a normalised functional. -/
theorem tmul_one_injective (hφ1 : φ 1 = 1) :
    Function.Injective fun m : TensorTower n => m ⊗ₜ[ℂ] (1 : A) := by
  intro m m' h
  have h1 := congrArg (fun z => TensorProduct.rid ℂ (TensorTower n)
    (TensorProduct.map LinearMap.id φ z)) h
  simpa [hφ1] using h1

/-- If `A` has trivial centre and a faithful positive functional, an element of
`M_n^{⊗ T} ⊗ A` that commutes with `1 ⊗ A` lies in `M_n^{⊗ T} ⊗ 1`. -/
theorem exists_eq_tmul_one_of_commute
    (hφpos : ∀ a : A, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r)
    (hA : ∀ a : A, (∀ b : A, b * a = a * b) → ∃ c : ℂ, a = c • (1 : A)) {T : Finset ℕ}
    {x : TensorTower n ⊗[ℂ] A} (hx : x ∈ ampLevel A (TensorTower.loc n T))
    (hc : ∀ a : A, ((1 : TensorTower n) ⊗ₜ[ℂ] a) * x = x * ((1 : TensorTower n) ⊗ₜ[ℂ] a)) :
    ∃ m ∈ TensorTower.loc n T, x = m ⊗ₜ[ℂ] (1 : A) := by
  classical
  obtain ⟨b, rfl⟩ := exists_eq_sum_of_single_tmul hx
  have hcard : (0 : ℝ) < (Fintype.card (TensorTower.Config n T) : ℝ)⁻¹ := by
    have : Nonempty (TensorTower.Config n T) := ⟨fun _ => 0⟩
    exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hb : ∀ j, ∀ a : A, a * b j = b j * a := by
    intro j a
    have h1 := hc a
    rw [Finset.mul_sum, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    have h2 : ∑ j, TensorTower.of T (Matrix.single j.1 j.2 (1 : ℂ)) ⊗ₜ[ℂ]
        (a * b j - b j * a) = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, TensorProduct.tmul_sub]
    exact sub_eq_zero.1 (eq_zero_of_sum_tmul_eq_zero hcard
      (tr_star_of_single_mul_of_single T) hφpos _ h2 j)
  choose c hc' using fun j => hA (b j) (hb j)
  refine ⟨∑ j, c j • TensorTower.of T (Matrix.single j.1 j.2 (1 : ℂ)),
    sum_mem fun j _ => (TensorTower.loc n T).smul_mem (TensorTower.of_mem_loc _) (c j), ?_⟩
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [hc' j]
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- The higher relative commutants of the amplified tower of matrix algebras: if `A` has trivial
centre and a faithful positive normalised functional, then
`(M_n^{⊗ i} ⊗ A)' ∩ (M_n^{⊗ j} ⊗ A)` consists of the elements `m ⊗ 1` with `m` in the algebra of
the sites `i, …, j - 1`. -/
theorem mem_relativeCommutant_ampLevel_iff (hφ1 : φ 1 = 1)
    (hφpos : ∀ a : A, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r)
    (hA : ∀ a : A, (∀ b : A, b * a = a * b) → ∃ c : ℂ, a = c • (1 : A)) (i j : ℕ)
    (x : TensorTower n ⊗[ℂ] A) :
    x ∈ relativeCommutant (ampLevel A (TensorTower.level n i))
        (ampLevel A (TensorTower.level n j)) ↔
      ∃ m ∈ TensorTower.interval n i j, x = m ⊗ₜ[ℂ] (1 : A) := by
  rw [mem_relativeCommutant_iff]
  constructor
  · rintro ⟨hx, hc⟩
    obtain ⟨m, hm, rfl⟩ := exists_eq_tmul_one_of_commute hφpos hA hx fun a =>
      hc _ (tmul_mem_ampLevel (one_mem _) a)
    refine ⟨m, TensorTower.mem_interval_iff.2 ⟨hm, fun s hs => ?_⟩, rfl⟩
    have h1 := hc _ (tmul_mem_ampLevel hs (1 : A))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h1
    exact tmul_one_injective hφ1 h1
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hmj, hmi⟩ := TensorTower.mem_interval_iff.1 hm
    refine ⟨tmul_mem_ampLevel hmj 1, fun y hy => ?_⟩
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, a, rfl⟩ := hy
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hmi s hs,
        mul_one, one_mul]
    | zero => rw [zero_mul, mul_zero]
    | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
    | smul c y _ hy => rw [smul_mul_assoc, mul_smul_comm, hy]

/-- The union of the higher relative commutants of the amplified tower of matrix algebras is a
copy of the union of the matrix algebras: `m ↦ m ⊗ 1` is a star-isomorphism onto it. -/
theorem exists_starAlgEquiv_iSup_relativeCommutant (hφ1 : φ 1 = 1)
    (hφpos : ∀ a : A, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r)
    (hA : ∀ a : A, (∀ b : A, b * a = a * b) → ∃ c : ℂ, a = c • (1 : A)) :
    ∃ Φ : TensorTower n ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (ampLevel A (TensorTower.level n 0))
        (ampLevel A (TensorTower.level n j)) : StarSubalgebra ℂ (TensorTower n ⊗[ℂ] A)),
      ∀ m, (Φ m : TensorTower n ⊗[ℂ] A) = m ⊗ₜ[ℂ] (1 : A) := by
  have hrc := mem_relativeCommutant_ampLevel_iff (n := n) hφ1 hφpos hA
  have hd : Directed (· ≤ ·) fun j => relativeCommutant (ampLevel A (TensorTower.level n 0))
      (ampLevel A (TensorTower.level n j)) :=
    (monotone_nat_of_le_succ fun j => relativeCommutant_mono le_rfl
      (ampLevel_mono (TensorTower.level_mono j))).directed_le
  have hmem : ∀ m : TensorTower n, m ⊗ₜ[ℂ] (1 : A) ∈
      (⨆ j, relativeCommutant (ampLevel A (TensorTower.level n 0))
        (ampLevel A (TensorTower.level n j)) : StarSubalgebra ℂ (TensorTower n ⊗[ℂ] A)) := by
    intro m
    obtain ⟨k, hk⟩ := TensorTower.exists_mem_loc_range m
    refine le_iSup (fun j => relativeCommutant (ampLevel A (TensorTower.level n 0))
      (ampLevel A (TensorTower.level n j))) k
      ((hrc 0 k _).2 ⟨m, TensorTower.mem_interval_iff.2 ⟨hk, fun y hy => ?_⟩, rfl⟩)
    rw [TensorTower.level_zero, StarSubalgebra.mem_bot] at hy
    obtain ⟨c, rfl⟩ := hy
    exact Algebra.commutes c m
  let ψ : TensorTower n →⋆ₐ[ℂ] (⨆ j, relativeCommutant (ampLevel A (TensorTower.level n 0))
      (ampLevel A (TensorTower.level n j)) : StarSubalgebra ℂ (TensorTower n ⊗[ℂ] A)) :=
    { toFun := fun m => ⟨m ⊗ₜ[ℂ] 1, hmem m⟩
      map_one' := Subtype.ext Algebra.TensorProduct.one_def.symm
      map_mul' := fun x y => Subtype.ext <| by
        show (x * y) ⊗ₜ[ℂ] (1 : A) = x ⊗ₜ[ℂ] 1 * y ⊗ₜ[ℂ] 1
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := Subtype.ext (TensorProduct.zero_tmul _ _)
      map_add' := fun x y => Subtype.ext (TensorProduct.add_tmul _ _ _)
      commutes' := fun c => Subtype.ext (Algebra.TensorProduct.algebraMap_apply c).symm
      map_star' := fun x => Subtype.ext <| by
        show (star x) ⊗ₜ[ℂ] (1 : A) = star (x ⊗ₜ[ℂ] 1)
        rw [TensorProduct.star_tmul, star_one] }
  have hinj : Function.Injective ψ := fun m m' h =>
    tmul_one_injective hφ1 (congrArg Subtype.val h)
  have hsurj : Function.Surjective ψ := by
    intro y
    have hy := y.2
    rw [← SetLike.mem_coe, StarSubalgebra.coe_iSup_of_directed hd, Set.mem_iUnion] at hy
    obtain ⟨j, hj⟩ := hy
    obtain ⟨m, -, hm⟩ := (hrc 0 j _).1 hj
    exact ⟨m, Subtype.ext hm.symm⟩
  exact ⟨StarAlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩, fun m => rfl⟩

end Amplified

/-- **The standard invariant of a factor in the matrices over it.** For a factor `M₀` of type
II₁ with its diagonal copy `N` in the `n × n` matrices `M` over `M₀`, the standard invariant of
`N ⊆ M` is the tensor λ-lattice of modulus `n`: the Jones tower is
`N ⊆ M_n ⊗ N ⊆ M_n ⊗ M_n ⊗ N ⊆ ⋯` and its higher relative commutants are those of the tower
of matrix algebras. -/
theorem isStandardInvariant_tensorLattice (n : ℕ) [NeZero n] {M₀ : VonNeumannAlgebra H}
    (hM₀ : M₀.IsIIOneFactor) :
    IsStandardInvariant (diagonalAlgebra (Fin n) M₀) (matrixAlgebra (Fin n) M₀)
      (tensorLattice n).toCommutingSquareLattice := by
  have hN := isIIOneFactor_diagonalAlgebra (Fin n) hM₀
  obtain ⟨τ, hτ⟩ := hN.2.2
  have hJ := (JonesTowerSanity.isJonesTower_diagonalAlgebra n hM₀ hτ).1
  have hφ1 := traceFunctional_one hτ
  have hφpos := exists_pos_traceFunctional hτ
  have hA : ∀ a : (diagonalAlgebra (Fin n) M₀).toStarSubalgebra, (∀ b, b * a = a * b) →
      ∃ c : ℂ, a = c • (1 : (diagonalAlgebra (Fin n) M₀).toStarSubalgebra) := by
    intro a ha
    obtain ⟨c, hc⟩ := hN.1 a a.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (ha ⟨g, hg⟩))
    exact ⟨c, Subtype.ext hc⟩
  have hrc := mem_relativeCommutant_ampLevel_iff (n := n) hφ1 hφpos hA
  obtain ⟨Φ, hΦ⟩ := exists_starAlgEquiv_iSup_relativeCommutant (n := n) hφ1 hφpos hA
  refine isStandardInvariant_toCommutingSquareLattice_iff.2
    ⟨_, _, _, _, _, _, _, _, hJ, Φ, fun i j x => ?_, fun j => ?_, fun x => ?_⟩
  · show x ∈ TensorTower.interval n i j ↔ _
    rw [hΦ, hrc i j]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨m, hm, hxm⟩ => tmul_one_injective hφ1 hxm ▸ hm⟩
  · exact hΦ _
  · rw [hΦ, ampTr_tmul, hφ1, mul_one]
    rfl

/-- A closed instance: the tensor λ-lattice of modulus `n` is the standard invariant of the
group von Neumann algebra of the permutations of `ℕ`, sitting diagonally in the `n × n` matrices
over it. -/
theorem isStandardInvariant_tensorLattice_groupVN (n : ℕ) [NeZero n] :
    IsStandardInvariant
      (diagonalAlgebra (Fin n) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))
      (matrixAlgebra (Fin n) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))
      (tensorLattice n).toCommutingSquareLattice :=
  isStandardInvariant_tensorLattice n GroupVonNeumann.isIIOneFactor_groupVN_perm_nat

/-- A standard invariant exists: some inclusion of factors of type II₁ has the tensor λ-lattice
of modulus `2` as its standard invariant. -/
theorem exists_isStandardInvariant_tensorLattice :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H),
      IsStandardInvariant N M (tensorLattice 2).toCommutingSquareLattice :=
  ⟨_, _, _, _, _, _, isStandardInvariant_tensorLattice_groupVN 2⟩

/-! ### Uniqueness -/

section Uniqueness

universe w'

variable {𝔅' : Type v} [Ring 𝔅'] [StarRing 𝔅'] [Algebra ℂ 𝔅'] [StarModule ℂ 𝔅']
  {K : Type w'} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Conjugate inclusions have isomorphic standard invariants.** Let `N ⊆ M` and `P ⊆ Q` be
inclusions of von Neumann algebras, on Hilbert spaces of any two universes, and let `θ` be a
star-isomorphism of `M` onto `Q` that carries `N` onto `P`. Then every standard invariant of
`N ⊆ M` is isomorphic, as a λ-lattice of commuting squares, to every standard invariant of
`P ⊆ Q`: the Jones tower of an inclusion is unique, so its relative commutants, with their
Jones projections and expectations, do not depend on the tower chosen. -/
theorem isomorphic_of_conjugate {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    {G₁ : CommutingSquareLattice 𝔄} {G₂ : CommutingSquareLattice 𝔅'}
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (hθ : ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N)
    (h₁ : IsStandardInvariant N M G₁) (h₂ : IsStandardInvariant P Q G₂) :
    G₁.Isomorphic G₂ := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hJ₀, φ, hφ⟩ := h₁
  obtain ⟨-, B', _, _, _, _, T', e', tr', hJ', φ', hφ'⟩ := h₂
  exact Tower.isomorphic_of_realisations (hJ₀.of_starAlgEquiv hJ'.isIIOneFactor_fst
    hJ'.isIIOneFactor_snd hJ'.le hJ'.index_ne_top θ hθ) hJ' φ hφ φ' hφ'

/-- **The standard invariant is unique up to isomorphism**: any two standard invariants of the
inclusion `N ⊆ M`, on algebras of any two universes, are isomorphic λ-lattices of commuting
squares. -/
theorem isomorphic {N M : VonNeumannAlgebra H} {G₁ : CommutingSquareLattice 𝔄}
    {G₂ : CommutingSquareLattice 𝔅'} (h₁ : IsStandardInvariant N M G₁)
    (h₂ : IsStandardInvariant N M G₂) : G₁.Isomorphic G₂ :=
  isomorphic_of_conjugate (StarAlgEquiv.refl ℂ _) (fun _ => Iff.rfl) h₁ h₂

/-- **Tracial λ-lattices with the same standard invariant are isomorphic with their traces**:
if the λ-lattices of commuting squares under two tracial λ-lattices are standard invariants of
one inclusion, the two tracial λ-lattices are isomorphic, by an isomorphism that preserves the
traces. -/
theorem isomorphic_of_isStandardInvariant {N M : VonNeumannAlgebra H} {G₁ : LambdaLattice 𝔄}
    {G₂ : LambdaLattice 𝔅'} (h₁ : IsStandardInvariant N M G₁.toCommutingSquareLattice)
    (h₂ : IsStandardInvariant N M G₂.toCommutingSquareLattice) : G₁.Isomorphic G₂ :=
  isomorphic_toCommutingSquareLattice_iff.1 (isomorphic h₁ h₂)

end Uniqueness

/-! ### Extremality -/

/-- **The standard invariant has a trace exactly when the inclusion is extremal.** A standard
invariant `G` of `N ⊆ M` is the λ-lattice of commuting squares under a tracial λ-lattice, one
with a trace that all its expectations preserve, exactly when `N ⊆ M` is extremal: the trace is
then that of the Jones tower, which the vertical expectations preserve only for an extremal
inclusion. -/
theorem exists_toCommutingSquareLattice_eq_iff_isExtremal {N M : VonNeumannAlgebra H}
    {G : CommutingSquareLattice 𝔄} (h : IsStandardInvariant N M G) :
    (∃ L : LambdaLattice 𝔄, L.toCommutingSquareLattice = G) ↔ IsExtremal N M := by
  constructor
  · rintro ⟨L, rfl⟩
    exact isExtremal h
  · intro hext
    obtain ⟨-, B, _, _, _, _, T, e, tr, hT, -⟩ := id h
    exact G.exists_toCommutingSquareLattice_eq_iff.2
      ((isomorphic h (isStandardInvariant_lattice hT)).exists_isTrace.2
        ⟨_, Tower.isTrace_lattice hT hext⟩)

/-- **A standard invariant without a trace.** The subfactor of type II₁ attached to the
subinterval of length `1 / 3`, of index `9 / 2`, is not extremal. It has a standard invariant, a
standard λ-lattice of commuting squares whose modulus has square `9 / 2`, and this is not the
λ-lattice of commuting squares under any tracial λ-lattice. -/
theorem exists_isStandardInvariant_subalgN_one_third :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (G : CommutingSquareLattice 𝔄),
      IsStandardInvariant
        (PartialTranslation.intervalData.{0}.subAlg
          (PartialTranslation.subalgN (1 / 3) (by norm_num) (by norm_num)))
        (PartialTranslation.intervalData.{0}.subAlg ⊤) G ∧
      G.IsStandard ∧ G.modulus ^ 2 = 9 / 2 ∧
      ¬ ∃ L : LambdaLattice 𝔄, L.toCommutingSquareLattice = G := by
  have hidx := PartialTranslation.jonesIndex_subalgN_one_third
  obtain ⟨𝔄, i1, i2, i3, i4, G, hG, hstd, hmod⟩ := exists_isStandardInvariant
    (PartialTranslation.isIIOneFactor_subalgN _ _) PartialTranslation.isIIOneFactor_interval
    (TracialData.subAlg_mono le_top) (hidx ▸ ENNReal.ofReal_ne_top)
  refine ⟨𝔄, i1, i2, i3, i4, G, hG, hstd, ?_, fun hL =>
    not_isExtremal_subalgN_one_third ((exists_toCommutingSquareLattice_eq_iff_isExtremal hG).1 hL)⟩
  rw [hidx] at hmod
  exact ((ENNReal.ofReal_eq_ofReal_iff (by norm_num) (sq_nonneg _)).1 hmod).symm

/-- A standard invariant is not in general the λ-lattice of commuting squares under a tracial
λ-lattice: some inclusion of factors of type II₁ has a standard invariant and no tracial one. -/
theorem exists_isStandardInvariant_and_forall_not_toCommutingSquareLattice :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H),
      (∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
        (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G) ∧
      ∀ (𝔅 : Type) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
        (L : LambdaLattice 𝔅), ¬ IsStandardInvariant N M L.toCommutingSquareLattice := by
  obtain ⟨𝔄, i1, i2, i3, i4, G, hG, -⟩ := exists_isStandardInvariant_subalgN_one_third
  exact ⟨_, _, _, _, _, _, ⟨𝔄, i1, i2, i3, i4, G, hG⟩, fun 𝔅 _ _ _ _ L hL =>
    not_isExtremal_subalgN_one_third (isExtremal hL)⟩

/-- **The universe of the union is immaterial**: a standard invariant of `N ⊆ M` on an algebra
of any universe is isomorphic to a standard invariant of `N ⊆ M` on an algebra of the lowest
universe. -/
theorem exists_isStandardInvariant_type {N M : VonNeumannAlgebra H}
    {G : CommutingSquareLattice 𝔄} (h : IsStandardInvariant N M G) :
    ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
      (G' : CommutingSquareLattice 𝔅), IsStandardInvariant N M G' ∧ G.Isomorphic G' := by
  obtain ⟨hN, hM, hNM, hidx⟩ := isIIOneFactor_and_index_ne_top h
  obtain ⟨B', _, _, _, _, T', e', tr', hJ'⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM hidx
  obtain ⟨𝔅, j1, j2, j3, j4, G', hG'⟩ := (Tower.lattice hJ').exists_isomorphic_type
  exact ⟨𝔅, j1, j2, j3, j4, G', of_isomorphic_lattice hJ' hG'.symm,
    (isomorphic h (isStandardInvariant_lattice.{w, w} hJ')).trans hG'⟩

/-- The same with the trace: an inclusion whose standard invariant is the λ-lattice of commuting
squares under a tracial λ-lattice, on an algebra of any universe, has one under an isomorphic
tracial λ-lattice on an algebra of the lowest universe. -/
theorem exists_isStandardInvariant_toCommutingSquareLattice_type {N M : VonNeumannAlgebra H}
    {G : LambdaLattice 𝔄} (h : IsStandardInvariant N M G.toCommutingSquareLattice) :
    ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
      (G' : LambdaLattice 𝔅),
      IsStandardInvariant N M G'.toCommutingSquareLattice ∧ G.Isomorphic G' := by
  obtain ⟨𝔅, j1, j2, j3, j4, G', hG', hiso⟩ := exists_isStandardInvariant_type h
  obtain ⟨tr', htr'⟩ := hiso.exists_isTrace.1 ⟨G.tr, G.isTrace_toCommutingSquareLattice⟩
  have hL := htr'.toCommutingSquareLattice_toLambdaLattice
  exact ⟨𝔅, j1, j2, j3, j4, htr'.toLambdaLattice, hL.symm ▸ hG',
    isomorphic_toCommutingSquareLattice_iff.1 (hL.symm ▸ hiso)⟩

/-- Every standard invariant of a factor of type II₁ in itself is isomorphic to the trivial
λ-lattice. -/
theorem isomorphic_trivial {M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
    (h : IsStandardInvariant M M G) :
    G.Isomorphic LambdaLattice.trivial.toCommutingSquareLattice :=
  isomorphic h (isStandardInvariant_trivial (isIIOneFactor_and_index_ne_top h).2.1)

/-- Every standard invariant of a factor `M₀` of type II₁ in the `n × n` matrices over it is
isomorphic to the tensor λ-lattice of modulus `n`. -/
theorem isomorphic_tensorLattice (n : ℕ) [NeZero n] {M₀ : VonNeumannAlgebra H}
    (hM₀ : M₀.IsIIOneFactor) {G : CommutingSquareLattice 𝔄}
    (h : IsStandardInvariant (diagonalAlgebra (Fin n) M₀) (matrixAlgebra (Fin n) M₀) G) :
    G.Isomorphic (tensorLattice n).toCommutingSquareLattice :=
  isomorphic h (isStandardInvariant_tensorLattice n hM₀)

/-! ### A twisted diagonal inclusion -/

section Twisted

open TwistedTower TensorTower

variable {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]

/-- If the higher relative commutants of a twisted tower are the torus-invariant parts of the
algebras of intervals of sites, their union is a copy of the union of the torus-invariant parts:
`m ↦ m ⊗ 1` is a star-isomorphism onto it. -/
theorem exists_starAlgEquiv_iSup_relativeCommutant_twistedLevel (A : StarSubalgebra ℂ C)
    (U : unitary C) {φ : C →ₗ[ℂ] ℂ} (hφ1 : φ 1 = 1)
    (hrc : ∀ (i j : ℕ) (x : TensorTower 2 ⊗[ℂ] C),
      x ∈ relativeCommutant (twistedLevel A U i) (twistedLevel A U j) ↔
        ∃ m ∈ torus i j, x = m ⊗ₜ[ℂ] (1 : C))
    (hmono : ∀ j, twistedLevel A U j ≤ twistedLevel A U (j + 1)) :
    ∃ Φ : torusTop ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (twistedLevel A U 0)
        (twistedLevel A U j) : StarSubalgebra ℂ (TensorTower 2 ⊗[ℂ] C)),
      ∀ m, (Φ m : TensorTower 2 ⊗[ℂ] C) = (m : TensorTower 2) ⊗ₜ[ℂ] (1 : C) := by
  have hd : Directed (· ≤ ·) fun j => relativeCommutant (twistedLevel A U 0)
      (twistedLevel A U j) :=
    (monotone_nat_of_le_succ fun j => relativeCommutant_mono le_rfl (hmono j)).directed_le
  have hmem : ∀ m : torusTop, (m : TensorTower 2) ⊗ₜ[ℂ] (1 : C) ∈
      (⨆ j, relativeCommutant (twistedLevel A U 0)
        (twistedLevel A U j) : StarSubalgebra ℂ (TensorTower 2 ⊗[ℂ] C)) := by
    intro m
    obtain ⟨k, hk⟩ := m.2
    exact le_iSup (fun j => relativeCommutant (twistedLevel A U 0) (twistedLevel A U j)) k
      ((hrc 0 k _).2 ⟨m, hk, rfl⟩)
  let ψ : torusTop →⋆ₐ[ℂ] (⨆ j, relativeCommutant (twistedLevel A U 0)
      (twistedLevel A U j) : StarSubalgebra ℂ (TensorTower 2 ⊗[ℂ] C)) :=
    { toFun := fun m => ⟨(m : TensorTower 2) ⊗ₜ[ℂ] 1, hmem m⟩
      map_one' := Subtype.ext Algebra.TensorProduct.one_def.symm
      map_mul' := fun x y => Subtype.ext <| by
        show ((x : TensorTower 2) * y) ⊗ₜ[ℂ] (1 : C) =
          (x : TensorTower 2) ⊗ₜ[ℂ] 1 * (y : TensorTower 2) ⊗ₜ[ℂ] 1
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := Subtype.ext (TensorProduct.zero_tmul _ _)
      map_add' := fun x y => Subtype.ext (TensorProduct.add_tmul _ _ _)
      commutes' := fun c => Subtype.ext (Algebra.TensorProduct.algebraMap_apply c).symm
      map_star' := fun x => Subtype.ext <| by
        show (star (x : TensorTower 2)) ⊗ₜ[ℂ] (1 : C) = star ((x : TensorTower 2) ⊗ₜ[ℂ] 1)
        rw [TensorProduct.star_tmul, star_one] }
  have hinj : Function.Injective ψ := fun m m' h =>
    Subtype.ext (tmul_one_injective (n := 2) hφ1 (congrArg Subtype.val h))
  have hsurj : Function.Surjective ψ := by
    intro y
    have hy := y.2
    rw [← SetLike.mem_coe, StarSubalgebra.coe_iSup_of_directed hd, Set.mem_iUnion] at hy
    obtain ⟨j, hj⟩ := hy
    obtain ⟨m, hm, hxm⟩ := (hrc 0 j _).1 hj
    exact ⟨⟨m, torus_le_torusTop 0 j hm⟩, Subtype.ext hxm.symm⟩
  exact ⟨StarAlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩, fun m => rfl⟩

/-- **The standard invariant of a twisted diagonal inclusion.** Let `θ` be the automorphism of
the von Neumann algebra `L(S_∞)` of the finitary permutations of `ℕ` given by conjugation with
the left translation by a shift; no power of `θ` is inner. The standard invariant of the
inclusion `{diag (x, θ x)} ⊆ M_2(L(S_∞))`, of index `4`, is the torus λ-lattice: the Jones tower
is the twisted tower, and its higher relative commutants are the torus-invariant parts of the
algebras of intervals of sites in the tower of matrix algebras. -/
theorem isStandardInvariant_torusLattice :
    IsStandardInvariant twistedSmall twistedLarge torusLattice.toCommutingSquareLattice := by
  have hJ := isJonesTower_twistedSmall_twistedLarge
  have hrc := mem_relativeCommutant_twistedLevel_iff permAlg permUnitary
    permUnitary_mul_mul_star_mem star_permUnitary_mul_mul_mem permTr_one permTr_pos
    permAlg_center permAlg_outer
  obtain ⟨Φ, hΦ⟩ := exists_starAlgEquiv_iSup_relativeCommutant_twistedLevel permAlg permUnitary
    permTr_one hrc hJ.2.2.2.2.1
  refine isStandardInvariant_toCommutingSquareLattice_iff.2
    ⟨_, _, _, _, _, _, _, _, hJ, Φ, fun i j x => ?_, fun j => ?_, fun x => ?_⟩
  · show (x : TensorTower 2) ∈ torus i j ↔ _
    rw [hΦ, hrc i j]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨m, hm, hxm⟩ =>
      tmul_one_injective (n := 2) permTr_one hxm ▸ hm⟩
  · exact hΦ _
  · rw [hΦ, ampTr_tmul, permTr_one, mul_one]
    rfl

end Twisted

/-- The torus λ-lattice is a standard invariant: some inclusion of factors of type II₁ has it as
its standard invariant. -/
theorem exists_isStandardInvariant_torusLattice :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H),
      IsStandardInvariant N M torusLattice.toCommutingSquareLattice :=
  ⟨_, _, _, _, _, _, isStandardInvariant_torusLattice⟩

/-- Every standard invariant of the twisted diagonal inclusion is isomorphic to the torus
λ-lattice. -/
theorem isomorphic_torusLattice {G : CommutingSquareLattice 𝔄}
    (h : IsStandardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge G) :
    G.Isomorphic torusLattice.toCommutingSquareLattice :=
  isomorphic h isStandardInvariant_torusLattice

/-- The relative commutant of the twisted diagonal inclusion is commutative: in every standard
invariant of it the elements of `A 0 1` commute with each other. -/
theorem mul_comm_of_isStandardInvariant_twisted {G : CommutingSquareLattice 𝔄}
    (h : IsStandardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge G) {x y : 𝔄}
    (hx : x ∈ G.alg 0 1) (hy : y ∈ G.alg 0 1) : x * y = y * x := by
  obtain ⟨φ, hφ, -, -, -⟩ := isomorphic_torusLattice h
  have h1 : (φ x : TensorTower 2) * (φ y : TensorTower 2) =
      (φ y : TensorTower 2) * (φ x : TensorTower 2) :=
    TensorTower.mul_comm_of_mem_torus_zero_one ((hφ 0 1 x).1 hx) ((hφ 0 1 y).1 hy)
  apply φ.injective
  rw [map_mul, map_mul]
  exact Subtype.ext h1

/-- The tensor λ-lattice of modulus `2`, the standard invariant of the untwisted inclusion of a
factor in the `2 × 2` matrices over it, is not a standard invariant of the twisted diagonal
inclusion of the same index: its algebra `A 0 1` of the `2 × 2` matrices is not commutative. -/
theorem not_isStandardInvariant_twisted_tensorLattice :
    ¬ IsStandardInvariant TwistedTower.twistedSmall TwistedTower.twistedLarge
      (tensorLattice 2).toCommutingSquareLattice := by
  intro h
  have hmem : ∀ k l : Fin 2, TensorTower.siteUnit 0 k l ∈
      (tensorLattice 2).toCommutingSquareLattice.alg 0 1 := fun k l =>
    TensorTower.loc_mono (by simp) (TensorTower.siteUnit_mem_loc 0 k l)
  have h1 := mul_comm_of_isStandardInvariant_twisted h (hmem 0 1) (hmem 1 0)
  rw [TensorTower.siteUnit_mul_siteUnit_same, TensorTower.siteUnit_mul_siteUnit_same] at h1
  have h2 := congrArg (fun z => TensorTower.siteUnit (n := 2) 0 0 0 * z) h1
  simp only [TensorTower.siteUnit_mul_siteUnit_same] at h2
  rw [TensorTower.siteUnit_mul_siteUnit_of_ne 0 (by decide)] at h2
  exact TensorTower.siteUnit_ne_zero 0 0 0 h2

/-- The standard invariant tells inclusions of the same index apart. The hyperfinite factor
`L(S_∞)` sits diagonally in the `2 × 2` matrices over it and in the twisted matrices, with index
`4` both times, but no star-isomorphism of the matrices onto the twisted matrices maps the
diagonal copy onto the twisted diagonal copy: the two inclusions are not conjugate. -/
theorem not_conjugate_twisted
    (θ : (matrixAlgebra (Fin 2)
        (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm)).toStarSubalgebra ≃⋆ₐ[ℂ]
      TwistedTower.twistedLarge.toStarSubalgebra)
    (hθ : ∀ x, (θ x : TwistedTower.PermSpace →L[ℂ] TwistedTower.PermSpace) ∈
        TwistedTower.twistedSmall ↔
      (x : TwistedTower.PermSpace →L[ℂ] TwistedTower.PermSpace) ∈
        diagonalAlgebra (Fin 2) (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm)) :
    False := by
  obtain ⟨hP, hQ, hPQ, hidx⟩ := isIIOneFactor_and_index_ne_top isStandardInvariant_torusLattice
  exact not_isStandardInvariant_twisted_tensorLattice (of_conjugate hP hQ hPQ hidx θ hθ
    (isStandardInvariant_tensorLattice 2 GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm))

/-! ### Inclusions without a standard invariant, and λ-lattices of the wrong inclusion -/

/-- An inclusion of infinite index has no standard invariant. -/
theorem not_isStandardInvariant_of_jonesIndex_eq_top {N M : VonNeumannAlgebra H}
    {G : CommutingSquareLattice 𝔄} (h : VonNeumannAlgebra.jonesIndex N M = ⊤) :
    ¬ IsStandardInvariant N M G :=
  fun hG => (isIIOneFactor_and_index_ne_top hG).2.2.2 h

/-- A concrete inclusion of factors of type II₁ without a standard invariant: the group von
Neumann algebra of the stabiliser of a point in that of the group of all permutations of an
infinite set. -/
theorem not_isStandardInvariant_groupVN_stabilizer {α : Type w} [Infinite α] (a : α)
    (G : CommutingSquareLattice 𝔄) :
    ¬ IsStandardInvariant (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm α) a))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm α))) G :=
  not_isStandardInvariant_of_jonesIndex_eq_top
    (GroupVonNeumann.jonesIndex_groupVN_stabilizer a).2.2.2

/-- An algebra that is not a factor of type II₁ has no standard invariant in any algebra. -/
theorem not_isStandardInvariant_of_not_isIIOneFactor {N M : VonNeumannAlgebra H}
    {G : CommutingSquareLattice 𝔄} (hN : ¬ N.IsIIOneFactor) : ¬ IsStandardInvariant N M G :=
  fun hG => hN (isIIOneFactor_and_index_ne_top hG).1

/-- The tensor λ-lattice of modulus `2` is not the standard invariant of an algebra in itself:
the index is `1` and not `4`. -/
theorem not_isStandardInvariant_self_tensorLattice (M : VonNeumannAlgebra H) :
    ¬ IsStandardInvariant M M (tensorLattice 2).toCommutingSquareLattice := by
  intro h
  have h1 := jonesIndex_eq h
  rw [jonesIndex_self (isIIOneFactor_and_index_ne_top h).2.1.2.2] at h1
  have h2 : ENNReal.ofReal ((tensorLattice 2).toCommutingSquareLattice.modulus ^ 2) = 4 := by
    show ENNReal.ofReal (((2 : ℕ) : ℝ) ^ 2) = 4
    norm_num
  rw [h2] at h1
  norm_num at h1

/-- The tensor λ-lattice of modulus `2` is not the standard invariant of an irreducible
inclusion: its algebra `A 0 1` is a copy of `M_2(ℂ)`, not the scalars. -/
theorem not_isStandardInvariant_tensorLattice_of_irreducible {N M : VonNeumannAlgebra H}
    (hNM : relativeCommutant N.toStarSubalgebra M.toStarSubalgebra = ⊥) :
    ¬ IsStandardInvariant N M (tensorLattice 2).toCommutingSquareLattice := by
  intro h
  have h1 := alg_zero_one_eq_bot h hNM
  have h2 : TensorTower.siteUnit (n := 2) 0 0 1 ∈
      (tensorLattice 2).toCommutingSquareLattice.alg 0 1 :=
    TensorTower.loc_mono (by simp) (TensorTower.siteUnit_mem_loc 0 0 1)
  rw [h1] at h2
  exact TensorTower.siteUnit_notMem_bot 0 (by decide) h2

/-- The trivial λ-lattice is not the standard invariant of a factor in the `n × n` matrices over
it for `n ≥ 2`: the index is `n²` and not `1`. -/
theorem not_isStandardInvariant_trivial_matrixAlgebra {M₀ : VonNeumannAlgebra H}
    (hM₀ : ∃ τ₀, M₀.IsTrace τ₀) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsStandardInvariant (diagonalAlgebra (Fin n) M₀) (matrixAlgebra (Fin n) M₀)
      LambdaLattice.trivial.toCommutingSquareLattice := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro h
  have h1 := jonesIndex_eq h
  rw [jonesIndex_diagonalAlgebra_matrixAlgebra (Fin n) hM₀, Fintype.card_fin] at h1
  have h2 : ENNReal.ofReal (LambdaLattice.trivial.toCommutingSquareLattice.modulus ^ 2) = 1 := by
    show ENNReal.ofReal ((1 : ℝ) ^ 2) = 1
    norm_num
  rw [h2] at h1
  have h3 : ((n ^ 2 : ℕ) : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_pow, Nat.cast_one]
    exact h1
  have h4 : n ^ 2 = 1 := Nat.cast_injective h3
  nlinarith

/-- The standard invariant of an inclusion that is not extremal is not the λ-lattice of
commuting squares under a tracial λ-lattice. -/
theorem not_isStandardInvariant_toCommutingSquareLattice_of_not_isExtremal
    {N M : VonNeumannAlgebra H} (hNM : ¬ IsExtremal N M) (G : LambdaLattice 𝔄) :
    ¬ IsStandardInvariant N M G.toCommutingSquareLattice :=
  fun h => hNM (isExtremal h)

end StandardInvariantSanity

end Subfactor
