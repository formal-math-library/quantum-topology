import Canon.Skein.Cluster.FockGoncharov.ClusterComplex.Normality
import Canon.Skein.Cluster.FockGoncharov.FiniteType

noncomputable section

namespace ClusterEnsemble.NormalitySanity

open ClusterEnsemble Seed

/-- `A₁`: one mutable vertex, `ε = 0`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a1 : Seed (Fin 1) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by simp

/-- The mutable index of `a1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a1k : {k // k ∉ a1.frozen} := ⟨0, fun h => h⟩

/-- The generator `s₀` of `W` for `a1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
abbrev g1 : a1.Simplex := a1.mutationCoxeterMatrix.simple a1k

/-- `A₂`: `ε = [[0,1],[-1,0]]`, nothing frozen.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a2 : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 1; -1, 0]
  ε_int i j _ := ⟨(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j, by
    fin_cases i <;> fin_cases j <;> simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The mutable index `i` of `a2`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def a2k (i : Fin 2) : {k // k ∉ a2.frozen} := ⟨i, fun h => h⟩

/-- The generator `s_i` of `W` for `a2`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
abbrev g2 (i : Fin 2) : a2.Simplex := a2.mutationCoxeterMatrix.simple (a2k i)

/-- If every mutation fixes `ε`, then `ε_w = ε` for all `w`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem exchangeMatrixAt_eq_of_fixed {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)
    (h : ∀ k : {k // k ∉ s.frozen}, matrixMutation (k : I) s.ε = s.ε) (w : s.Simplex) :
    s.exchangeMatrixAt w = s.ε := by
  rw [exchangeMatrixAt]
  generalize w⁻¹ = u
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_left
    (p := fun u => s.mutationAction u s.ε = s.ε) u (by rw [map_one]; rfl) fun u i ih => ?_
  beta_reduce at ih ⊢
  rw [map_mul, Equiv.Perm.mul_apply, ih, CoxeterMatrix.toCoxeterSystem_simple,
    mutationAction_simple_eq, h]

/-- Left multiplication by `u ∈ W` on the vertices of `S`: `w W_{≠j} ↦ u w W_{≠j}`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21–22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def leftMul {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) (u : s.Simplex) :
    Equiv.Perm s.Vertex :=
  Equiv.sigmaCongrRight fun _ => MulAction.toPerm u

/-- `leftMul u (vertex w j) = vertex (u w) j`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem leftMul_vertex {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) (u w : s.Simplex)
    (j : I) : leftMul s u (s.vertex w j) = s.vertex (u * w) j :=
  rfl

/-- If every mutation fixes `ε`, left multiplication lies in `D` (by the converse criterion).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem leftMul_mem {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)
    (h : ∀ k : {k // k ∉ s.frozen}, matrixMutation (k : I) s.ε = s.ε) (u : s.Simplex) :
    leftMul s u ∈ s.exchangeStabilizer :=
  mem_exchangeStabilizer_of (τ := (u * ·)) (σ := 1) _
    (fun w => ⟨u⁻¹ * w, mul_inv_cancel_left u w⟩) (fun _ _ => rfl)
    fun w a b => by rw [exchangeMatrixAt_eq_of_fixed s h, exchangeMatrixAt_eq_of_fixed s h]; rfl

/-- Every mutation fixes the zero matrix of `a1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Remark, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_fixed : ∀ k : {k // k ∉ a1.frozen}, matrixMutation (k : Fin 1) a1.ε = a1.ε :=
  fun _ => by ext; simp [matrixMutation, a1]

/-- Left multiplication by `s₀` as an element of `D` for `a1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def d1 : a1.exchangeStabilizer := ⟨leftMul a1 g1, leftMul_mem a1 a1_fixed g1⟩

/-- `s₀ s₀ = 1` in `W` for `a1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem g1_mul_self : g1 * g1 = 1 := by
  rw [g1, ← CoxeterMatrix.toCoxeterSystem_simple]
  exact CoxeterSystem.simple_mul_simple_self _ _

/-- `d1` carries the initial simplex to `s₀`, and `s₀` back to the initial simplex.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem transportSimplex_d1 : transportSimplex d1 1 = g1 ∧ transportSimplex d1 g1 = 1 := by
  refine ⟨transportSimplex_eq_of_apply d1 fun j => ⟨j, ?_⟩,
    transportSimplex_eq_of_apply d1 fun j => ⟨j, ?_⟩⟩
  · change leftMul a1 g1 (a1.vertex 1 j) = _
    rw [leftMul_vertex, mul_one]
  · change leftMul a1 g1 (a1.vertex g1 j) = _
    rw [leftMul_vertex, g1_mul_self]

/-- `d1` keeps the decoration: `decorationPerm d1 = 1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem decorationPerm_d1 : decorationPerm d1 = 1 :=
  decorationPerm_eq_of_apply d1 (w := 1) (w' := g1) fun j => by
    change leftMul a1 g1 (a1.vertex 1 j) = _
    rw [leftMul_vertex, mul_one]
    rfl

/-- `d1` is an involution of `D`: `d1 d1 = 1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem d1_mul_self : d1 * d1 = 1 := by
  refine Subtype.ext (Equiv.ext fun v => ?_)
  obtain ⟨j, q⟩ := v
  induction q using QuotientGroup.induction_on with
  | H w =>
    change leftMul a1 g1 (leftMul a1 g1 (a1.vertex w j)) = a1.vertex w j
    rw [leftMul_vertex, leftMul_vertex, ← mul_assoc, g1_mul_self, one_mul]

/-- In `Frac ℤ[X₀]`, `X₀⁻¹ ≠ X₀`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem inv_var_ne_var :
    (algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
      (MvPolynomial.X 0))⁻¹ ≠
    algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
      (MvPolynomial.X 0) := by
  set F := FractionRing (MvPolynomial (Fin 1) ℤ)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) F
  have hx0 : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (MvPolynomial.X_ne_zero 0)
  intro h
  have hxx : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) *
      algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) = 1 := by
    calc _ = algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) *
          (algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0))⁻¹ := by rw [h]
      _ = 1 := mul_inv_cancel₀ hx0
  have h1 : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0 * MvPolynomial.X 0) =
      algebraMap (MvPolynomial (Fin 1) ℤ) F 1 := by
    rw [map_mul, map_one]
    exact hxx
  have h3 := congrArg MvPolynomial.constantCoeff (hinj h1)
  simp at h3

/-- In `Frac ℤ[X₀]`, `2/X₀ ≠ X₀`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem two_div_var_ne_var :
    2 / algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
      (MvPolynomial.X 0) ≠
    algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
      (MvPolynomial.X 0) := by
  set F := FractionRing (MvPolynomial (Fin 1) ℤ)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) F
  have hx0 : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (MvPolynomial.X_ne_zero 0)
  intro h
  rw [div_eq_iff hx0] at h
  have h2 : algebraMap (MvPolynomial (Fin 1) ℤ) F 2 =
      algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0 * MvPolynomial.X 0) := by
    rw [map_mul, map_ofNat]
    exact h
  have h3 := congrArg MvPolynomial.constantCoeff (hinj h2)
  simp only [map_mul, MvPolynomial.constantCoeff_X, mul_zero] at h3
  rw [map_ofNat] at h3
  norm_num at h3

/-- The generic X-coordinate of `a1` at `s₀` is `X₀⁻¹`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_genericX_g1 :
    a1.genericXAssignment g1 0 =
      (algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
        (MvPolynomial.X 0))⁻¹ := by
  obtain ⟨h0, -, -, -, hadd, -⟩ := positiveCone_props (Fin 1)
  have hmem := a1.genericXAssignment_spec.2
  have hne : ∀ y ∈ positiveCone (Fin 1), y ≠ 0 := fun y hy h => h0 (h ▸ hy)
  have e := a1.xAssignmentOf_mul_simple _ (fun j => algebraMap (MvPolynomial (Fin 1) ℤ)
    (FractionRing (MvPolynomial (Fin 1) ℤ)) (MvPolynomial.X (R := ℤ) j)) 1 a1k
  rw [one_mul] at e
  change a1.genericXAssignment g1 = _ at e
  rw [e, xSeedMutation_snd]
  · simp [xMutation, a1k, xAssignmentOf_one]
  · refine ⟨fun b => a1.exchangeMatrixAt_integral 1 b _ fun h => a1k.2 h.2, ?_, ?_⟩
    · exact hne _ (hmem 1 0)
    · exact hne _ (hadd _ (hmem 1 0))

/-- The generic A-coordinate of `a1` at the vertex of `s₀` is `2/X₀` (`A A' = 1 + 1`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_genericA_g1 :
    a1.genericAAssignment (a1.vertex g1 0) =
      2 / algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
        (MvPolynomial.X 0) := by
  set F := FractionRing (MvPolynomial (Fin 1) ℤ)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) F
  obtain ⟨h0, -, -, -, -, hX⟩ := positiveCone_props (Fin 1)
  have hx0 : algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X 0) ≠ 0 :=
    fun h => h0 (h ▸ hX 0)
  have htwo : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap (MvPolynomial (Fin 1) ℤ) F 2 from (map_ofNat _ 2).symm]
    exact (map_ne_zero_iff _ hinj).2 two_ne_zero
  have hs : g1⁻¹ = g1 := a1.mutationCoxeterMatrix.toCoxeterSystem.inv_simple _
  set x : Fin 1 → F := fun j => algebraMap (MvPolynomial (Fin 1) ℤ) F (MvPolynomial.X j)
  have hN : aNumerator F (0 : Fin 1) (a1.ε, x) = 2 := by
    simp [aNumerator, a1]
    norm_num
  have hgood : (∀ b, ∃ z : ℤ, a1.ε 0 b = z) ∧ a1.ε 0 0 = 0 ∧ x 0 ≠ 0 ∧
      aNumerator F (0 : Fin 1) (a1.ε, x) ≠ 0 :=
    ⟨fun b => ⟨0, by simp [a1]⟩, by simp [a1], hx0, by rw [hN]; exact htwo⟩
  rw [genericAAssignment, aAssignmentOf_vertex, hs, aSeedAction_simple]
  have hsnd : (aSeedMutation F ((a1k : Fin 1)) (a1.ε, x)).2 = aMutation F (0 : Fin 1) (a1.ε, x) :=
    if_pos hgood
  change (aSeedMutation F ((a1k : Fin 1)) (a1.ε, x)).2 0 = _
  rw [hsnd, aMutation_self, hN]

/-- The variables of `Frac ℤ[X₀, X₁]`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
abbrev x2 (j : Fin 2) : FractionRing (MvPolynomial (Fin 2) ℤ) :=
  algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ)) (MvPolynomial.X j)

/-- The X-mutation of `A₂` in the direction `0`: `(X₀, X₁) ↦ (X₀⁻¹, X₁ (1 + X₀))` (here
`ε_10 = −1`: the factor is `(1 + X₀^{−sgn(−1)})^{1}`; a reading with `ε_01` in place of `ε_10`
would give `X₁ (1 + X₀⁻¹)⁻¹`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem xMutation_a2 :
    xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 0 (a2.ε, x2) 0 = (x2 0)⁻¹ ∧
    xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 0 (a2.ε, x2) 1 = x2 1 * (1 + x2 0) := by
  have hfl : ⌊(-1 : ℚ)⌋ = -1 := by norm_num
  refine ⟨by simp [xMutation], ?_⟩
  simp [xMutation, a2, hfl]

/-- `X₀ X₁ ≠ X₁` in `ℤ[X₀, X₁]` (evaluate at `(2, 1)`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem X0X1_ne_X1 :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ MvPolynomial.X 1 := by
  intro h
  have e := congrArg (MvPolynomial.eval ![(2 : ℤ), 1]) h
  simp at e

/-- Application of `injective_aeval_xMutation` at `A₂`, direction `0`: the new coordinates
`X₀⁻¹` and `X₁ (1 + X₀)` satisfy no relation `X'₀ X'₁ = X'₁` (the images of `X₀ X₁` and `X₁`
differ).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a2_xMutation_independent :
    MvPolynomial.aeval (R := ℤ) (xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 0 (a2.ε, x2))
        (MvPolynomial.X 0 * MvPolynomial.X 1) ≠
      MvPolynomial.aeval (R := ℤ) (xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 0
        (a2.ε, x2)) (MvPolynomial.X 1) :=
  (injective_aeval_xMutation (0 : Fin 2) a2.ε).ne X0X1_ne_X1

/-- Application of `injective_aeval_xMutation_of_away` at `A₂`, direction `1`, through the
localisation `ℤ[X₀, X₁][(X₁ (1 + X₁))⁻¹]`: the new coordinates are distinct,
`X₀ (1 + X₁⁻¹)⁻¹ ≠ X₁⁻¹`, and their product is not `1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a2_xMutation_one_independent :
    xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 1 (a2.ε, x2) 0 ≠
        xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 1 (a2.ε, x2) 1 ∧
      xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 1 (a2.ε, x2) 0 *
        xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 1 (a2.ε, x2) 1 ≠ 1 := by
  have hinj := injective_aeval_xMutation_of_away (1 : Fin 2) a2.ε
    (Localization.Away (MvPolynomial.X 1 * (1 + MvPolynomial.X 1) : MvPolynomial (Fin 2) ℤ))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : MvPolynomial.aeval (R := ℤ) (xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 1
        (a2.ε, x2)) (MvPolynomial.X 0) = MvPolynomial.aeval (R := ℤ)
          (xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 1 (a2.ε, x2))
            (MvPolynomial.X 1) := by
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, h]
    exact MvPolynomial.X_injective (σ := Fin 2) (R := ℤ) |>.ne (by decide) (hinj e)
  · have e : MvPolynomial.aeval (R := ℤ) (xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 1
        (a2.ε, x2)) (MvPolynomial.X 0 * MvPolynomial.X 1) = MvPolynomial.aeval (R := ℤ)
          (xMutation (FractionRing (MvPolynomial (Fin 2) ℤ)) 1 (a2.ε, x2)) 1 := by
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, h, map_one]
    have e2 := congrArg (MvPolynomial.eval ![(2 : ℤ), 1]) (hinj e)
    simp at e2

/-- Application of `injective_aeval_genericX` at `A₂` and the simplex `s₀ s₁`: the two generic
X-coordinates there are distinct (the images of the distinct variables `X₀`, `X₁`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Lemma 2.13 and the Remark after it, pdf p. 21–22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a2_genericX_ne : a2.genericXAssignment (g2 0 * g2 1) 0 ≠
    a2.genericXAssignment (g2 0 * g2 1) 1 := fun h => by
  have e : MvPolynomial.aeval (R := ℤ) (fun j => a2.genericXAssignment (g2 0 * g2 1) j)
      (MvPolynomial.X 0) = MvPolynomial.aeval (R := ℤ)
        (fun j => a2.genericXAssignment (g2 0 * g2 1) j) (MvPolynomial.X 1) := by
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, h]
  exact MvPolynomial.X_injective (σ := Fin 2) (R := ℤ) |>.ne (by decide)
    (a2.injective_aeval_genericX _ e)

/-- Application of `exists_specialisationX` at `A₁` and `d1`: the X-specialisation is a field
map with `X₀ ↦ X₀⁻¹` (the generic X-coordinate at `s₀`), not the identity.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Definition 2.14 and the proof of Lemma 2.15, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_specialisationX :
    ∃ ψ : FractionRing (MvPolynomial (Fin 1) ℤ) →+* FractionRing (MvPolynomial (Fin 1) ℤ),
      ψ (algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
        (MvPolynomial.X 0)) =
        (algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
          (MvPolynomial.X 0))⁻¹ ∧
      ψ ≠ RingHom.id _ := by
  obtain ⟨ψ, hψ⟩ := a1.exists_specialisationX d1
  have h0 : ψ (algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
      (MvPolynomial.X 0)) = (algebraMap (MvPolynomial (Fin 1) ℤ)
        (FractionRing (MvPolynomial (Fin 1) ℤ)) (MvPolynomial.X 0))⁻¹ := by
    rw [hψ 0, transportSimplex_d1.1, decorationPerm_d1, Equiv.Perm.one_apply]
    exact a1_genericX_g1
  refine ⟨ψ, h0, fun h => inv_var_ne_var ?_⟩
  rw [← h0, h, RingHom.id_apply]

/-- The transported generic X-coordinates of `A₁` by `d1` are the image of the generic ones
under a field map (the X-specialisation, by `transportX_genericXAssignment_eq_map`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Definition 2.14 and the proof of Lemma 2.15, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_transportX_eq_map :
    ∃ ψ : FractionRing (MvPolynomial (Fin 1) ℤ) →+* FractionRing (MvPolynomial (Fin 1) ℤ),
      transportX d1 a1.genericXAssignment = fun w a => ψ (a1.genericXAssignment w a) :=
  let ⟨ψ, hψ⟩ := a1.exists_specialisationX d1
  ⟨ψ, transportX_genericXAssignment_eq_map d1 ψ hψ⟩

/-- `d1 ∉ ∆_X`: it moves the generic X-coordinate at the initial simplex, `X₀ ↦ X₀⁻¹`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem d1_not_mem_coordinateStabilizerX :
    (d1 : Equiv.Perm a1.Vertex) ∉ a1.coordinateStabilizerX := by
  rw [mem_coordinateStabilizerX_iff]
  rintro ⟨h, hX⟩
  have e := congrFun (congrFun hX 1) 0
  change transportX d1 a1.genericXAssignment 1 0 = _ at e
  rw [transportX, transportSimplex_d1.1, decorationPerm_d1, Equiv.Perm.one_apply,
    a1_genericX_g1, a1.genericXAssignment_spec.1.2 0] at e
  exact inv_var_ne_var e

/-- `d1 ∉ ∆_A`: it moves the generic A-coordinate at the initial vertex, `X₀ ↦ 2/X₀`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem d1_not_mem_coordinateStabilizerA :
    (d1 : Equiv.Perm a1.Vertex) ∉ a1.coordinateStabilizerA := by
  rw [mem_coordinateStabilizerA_iff]
  rintro ⟨-, hA⟩
  have e := hA (a1.vertex 1 0)
  change a1.genericAAssignment (leftMul a1 g1 (a1.vertex 1 0)) = _ at e
  rw [leftMul_vertex, mul_one, a1_genericA_g1, a1.genericAAssignment_spec.1.2 0] at e
  exact two_div_var_ne_var e

/-- The quotients of `D` by `∆_A`, `∆_X`, `∆` are groups by the module's instances.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
Lemma 2.15 and 'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem modularQuotient_groups {I : Type} [Fintype I] [DecidableEq I] (s : Seed I) :
    Nonempty (Group (s.ModularQuotient s.coordinateStabilizerA)) ∧
      Nonempty (Group (s.ModularQuotient s.coordinateStabilizerX)) ∧
      Nonempty (Group (s.ModularQuotient s.coordinateStabilizer)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- In `Γ_X = D/∆_X` of `A₁` (the group law of the instance `normalX`) the class of `d1` has
order exactly two.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_modularQuotientX_d1 :
    (QuotientGroup.mk d1 : a1.ModularQuotient a1.coordinateStabilizerX) ≠ 1 ∧
      (QuotientGroup.mk d1 : a1.ModularQuotient a1.coordinateStabilizerX) *
        QuotientGroup.mk d1 = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
    exact d1_not_mem_coordinateStabilizerX h
  · rw [← QuotientGroup.mk_mul, d1_mul_self, QuotientGroup.mk_one]

/-- In `Γ_A = D/∆_A` of `A₁` (the group law of the instance `normalA`) the class of `d1` has
order exactly two.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_modularQuotientA_d1 :
    (QuotientGroup.mk d1 : a1.ModularQuotient a1.coordinateStabilizerA) ≠ 1 ∧
      (QuotientGroup.mk d1 : a1.ModularQuotient a1.coordinateStabilizerA) *
        QuotientGroup.mk d1 = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
    exact d1_not_mem_coordinateStabilizerA h
  · rw [← QuotientGroup.mk_mul, d1_mul_self, QuotientGroup.mk_one]

/-- In the quotient group `Γ := D/∆` of Lemma 2.15, for `A₁` (the group law of the instance
`normal`) the class of `d1` has order exactly two.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
the sentence after Definition 2.14 and Lemma 2.15, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem a1_modularQuotient_d1 :
    (QuotientGroup.mk d1 : a1.ModularQuotient a1.coordinateStabilizer) ≠ 1 ∧
      (QuotientGroup.mk d1 : a1.ModularQuotient a1.coordinateStabilizer) *
        QuotientGroup.mk d1 = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, coordinateStabilizer,
      Subgroup.mem_inf] at h
    exact d1_not_mem_coordinateStabilizerX h.2
  · rw [← QuotientGroup.mk_mul, d1_mul_self, QuotientGroup.mk_one]

/-- Two mutable vertices, `ε = 0` (`A₁ × A₁`): `W` is the infinite dihedral group and every left
multiplication lies in `D`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def b2 : Seed (Fin 2) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by simp

/-- The mutable index `i` of `b2`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def b2k (i : Fin 2) : {k // k ∉ b2.frozen} := ⟨i, fun h => h⟩

/-- The mutable indices of `b2` are told apart by their values.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 1.6, pdf p. 7.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
@[simp] theorem b2k_inj (i j : Fin 2) : b2k i = b2k j ↔ i = j :=
  ⟨fun h => congrArg Subtype.val h, fun h => h ▸ rfl⟩

/-- The generator `s_i` of `W` for `b2`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
abbrev h2 (i : Fin 2) : b2.Simplex := b2.mutationCoxeterMatrix.simple (b2k i)

/-- Every mutation fixes the zero matrix of `b2`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (12), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem b2_fixed : ∀ k : {k // k ∉ b2.frozen}, matrixMutation (k : Fin 2) b2.ε = b2.ε :=
  fun _ => by ext; simp [matrixMutation, b2]

/-- Left multiplication by `u` as an element of `D` for `b2`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def e2 (u : b2.Simplex) : b2.exchangeStabilizer := ⟨leftMul b2 u, leftMul_mem b2 b2_fixed u⟩

/-- The normal form of `s₁ s₀ s₁ s₀` is `[1, 0, 1, 0]`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem b2_normalForm_1010 :
    b2.normalForm (h2 1 * h2 0 * h2 1 * h2 0) = [b2k 1, b2k 0, b2k 1, b2k 0] := by
  simp only [normalForm, map_mul, Equiv.Perm.mul_apply, wordAction_simple_eq]
  simp [wordPerm, wordStep]

/-- A word whose normal form holds the letter `0` is not in `W_{≠0}`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem not_mem_vertexStabilizer_zero {u : b2.Simplex} (hu : b2k 0 ∈ b2.normalForm u) :
    u ∉ b2.vertexStabilizer 0 := fun h =>
  b2.wordAction_avoid h ⟨[], List.IsChain.nil⟩ (by simp) (b2k 0) hu rfl

/-- `D` is not abelian for `b2`: left multiplications by `s₀` and `s₁` do not commute (they
carry the vertex `0` of the initial simplex to the vertices `0` of `s₀ s₁` and `s₁ s₀`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem b2_not_comm : e2 (h2 0) * e2 (h2 1) ≠ e2 (h2 1) * e2 (h2 0) := by
  intro h
  have e := congrArg (fun d : b2.exchangeStabilizer =>
    (d : Equiv.Perm b2.Vertex) (b2.vertex 1 0)) h
  change leftMul b2 (h2 0) (leftMul b2 (h2 1) (b2.vertex 1 0)) =
    leftMul b2 (h2 1) (leftMul b2 (h2 0) (b2.vertex 1 0)) at e
  rw [leftMul_vertex, leftMul_vertex, leftMul_vertex, leftMul_vertex, mul_one, mul_one,
    vertex_eq_vertex_iff] at e
  have hinv : ∀ i, (h2 i)⁻¹ = h2 i := fun i =>
    b2.mutationCoxeterMatrix.toCoxeterSystem.inv_simple _
  rw [mul_inv_rev, hinv, hinv, ← mul_assoc] at e
  refine not_mem_vertexStabilizer_zero ?_ e
  rw [b2_normalForm_1010]
  simp

/-- The parity of the letter `a` in a word: `W → ℤˣ`, `s_k ↦ −1` if `k = a`, else `1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
def chi (a : Fin 2) : b2.Simplex →* ℤˣ :=
  b2.mutationCoxeterMatrix.toCoxeterSystem.lift ⟨fun k => if (k : Fin 2) = a then -1 else 1,
    fun k l => by
      by_cases h : k = l
      · subst h
        simp only [mutationCoxeterMatrix, Matrix.of_apply, if_true, pow_one]
        split_ifs <;> simp
      · simp [mutationCoxeterMatrix, h]⟩

/-- `chi a s_k = −1` if `k = a`, else `1`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem chi_simple (a : Fin 2) (k : {k // k ∉ b2.frozen}) :
    chi a (b2.mutationCoxeterMatrix.simple k) = if (k : Fin 2) = a then -1 else 1 :=
  b2.mutationCoxeterMatrix.toCoxeterSystem.lift_apply_simple _ k

/-- The generic X-coordinates of `b2`: `X(w, a) = X_a^{±1}`, the sign the parity of the letter
`a` in `w` (with `ε = 0` the X-mutation (13) inverts `X_k` and fixes the others).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (13), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem b2_genericX (w : b2.Simplex) (a : Fin 2) :
    b2.genericXAssignment w a = x2 a ^ ((chi a w : ℤˣ) : ℤ) := by
  refine b2.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
    (p := fun w => ∀ a, b2.genericXAssignment w a = x2 a ^ ((chi a w : ℤˣ) : ℤ)) w
    (fun a => ?_) (fun w k ih a => ?_) a
  · rw [b2.genericXAssignment_spec.1.2 a, map_one, Units.val_one, zpow_one]
  · rw [CoxeterMatrix.toCoxeterSystem_simple, b2.genericXAssignment_spec.1.1.2 w k a,
      exchangeMatrixAt_eq_of_fixed b2 b2_fixed, map_mul, chi_simple]
    by_cases hk : a = k
    · rw [if_pos hk, if_pos hk.symm, ← hk, ih, Units.val_mul, Units.val_neg, Units.val_one,
        mul_neg_one, zpow_neg]
    · rw [if_neg hk, if_neg (Ne.symm hk), ih, mul_one]
      simp [b2]

/-- The generic A-coordinates of `b2`: `A(vertex w j)` is `X_j` or `2/X_j` by the parity of the
letter `j` in `w` (with `ε = 0` the A-mutation (14) reads `A_k A'_k = 1 + 1`).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
formula (14), pdf p. 8.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem b2_genericA (w : b2.Simplex) (j : Fin 2) :
    b2.genericAAssignment (b2.vertex w j) = if chi j w = 1 then x2 j else 2 / x2 j := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ)
    (FractionRing (MvPolynomial (Fin 2) ℤ))
  have htwo : (2 : FractionRing (MvPolynomial (Fin 2) ℤ)) ≠ 0 := by
    rw [show (2 : FractionRing (MvPolynomial (Fin 2) ℤ)) =
      algebraMap (MvPolynomial (Fin 2) ℤ) _ 2 from (map_ofNat _ 2).symm]
    exact (map_ne_zero_iff _ hinj).2 two_ne_zero
  have hA := b2.genericAAssignment_spec.1.1
  refine b2.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
    (p := fun w => ∀ j, b2.genericAAssignment (b2.vertex w j) =
      if chi j w = 1 then x2 j else 2 / x2 j) w (fun j => ?_) (fun w k ih j => ?_) j
  · rw [b2.genericAAssignment_spec.1.2 j, map_one, if_pos rfl]
  · rw [CoxeterMatrix.toCoxeterSystem_simple, map_mul, chi_simple]
    by_cases hj : j = k
    · obtain ⟨k, hk⟩ := k
      change j = k at hj
      subst hj
      have hlaw := hA.2 w ⟨j, hk⟩
      rw [exchangeMatrixAt_eq_of_fixed b2 b2_fixed] at hlaw
      have h2 : b2.genericAAssignment (b2.vertex (w * b2.mutationCoxeterMatrix.simple ⟨j, hk⟩) j)
          = 2 / b2.genericAAssignment (b2.vertex w j) := by
        rw [eq_div_iff (hA.1 _)]
        rw [hlaw]
        simp [b2]
        norm_num
      rw [h2, ih, if_pos rfl]
      rcases Int.units_eq_one_or (chi j w) with hc | hc
      · rw [hc, if_pos rfl, if_neg (by decide)]
      · rw [hc, if_neg (by decide), if_pos (by decide), div_div_cancel₀ htwo]
    · rw [if_neg (Ne.symm hj), mul_one, vertex_mul_simple_of_ne b2 w k hj, ih]

/-- `chi a (s₀ s₁ s₀ s₁) = 1` for both letters.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
pdf p. 21.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem chi_rot (a : Fin 2) : chi a (h2 0 * h2 1 * h2 0 * h2 1) = 1 := by
  simp only [map_mul, chi_simple]
  fin_cases a <;> simp [b2k]

/-- Left multiplication by `u` carries the simplex `w` to `u w`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem transportSimplex_e2 (u w : b2.Simplex) : transportSimplex (e2 u) w = u * w :=
  transportSimplex_eq_of_apply (e2 u) fun j => ⟨j, rfl⟩

/-- Left multiplication keeps the decorations.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem decorationPerm_e2 (u : b2.Simplex) : decorationPerm (e2 u) = 1 :=
  decorationPerm_eq_of_apply (e2 u) (w := 1) (w' := u) fun j => by
    change leftMul b2 u (b2.vertex 1 j) = _
    rw [leftMul_vertex, mul_one]
    rfl

/-- Left multiplication by `s₀ s₁ s₀ s₁` lies in `∆ = ∆_A ∩ ∆_X` for `b2` (it is not the unit:
it moves the vertex `0` of the initial simplex).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm,
Definition 2.14 and 'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem e2_rot_mem : leftMul b2 (h2 0 * h2 1 * h2 0 * h2 1) ∈ b2.coordinateStabilizer ∧
    leftMul b2 (h2 0 * h2 1 * h2 0 * h2 1) ≠ 1 := by
  refine ⟨Subgroup.mem_inf.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · rw [mem_coordinateStabilizerA_iff]
    refine ⟨leftMul_mem b2 b2_fixed _, fun v => ?_⟩
    obtain ⟨w, hw⟩ := b2.exists_vertex_eq v
    rw [← hw, leftMul_vertex, b2_genericA, b2_genericA, map_mul, chi_rot, one_mul]
  · rw [mem_coordinateStabilizerX_iff]
    refine ⟨leftMul_mem b2 b2_fixed _, funext fun w => funext fun a => ?_⟩
    change transportX (e2 (h2 0 * h2 1 * h2 0 * h2 1)) b2.genericXAssignment w a = _
    rw [transportX, transportSimplex_e2, decorationPerm_e2, Equiv.Perm.one_apply, b2_genericX,
      b2_genericX, map_mul, chi_rot, one_mul]
  · have e := congrArg (fun γ : Equiv.Perm b2.Vertex => γ (b2.vertex 1 0)) h
    change leftMul b2 _ (b2.vertex 1 0) = b2.vertex 1 0 at e
    rw [leftMul_vertex, mul_one, vertex_eq_vertex_iff, mul_one] at e
    have hinv : ∀ i, (h2 i)⁻¹ = h2 i := fun i =>
      b2.mutationCoxeterMatrix.toCoxeterSystem.inv_simple _
    have hw : (h2 0 * h2 1 * h2 0 * h2 1)⁻¹ = h2 1 * h2 0 * h2 1 * h2 0 := by
      simp only [mul_inv_rev, hinv, mul_assoc]
    rw [hw] at e
    refine not_mem_vertexStabilizer_zero ?_ e
    rw [b2_normalForm_1010]
    simp

/-- Application of `normal_coordinateStabilizerX` at `b2` (where `D` is not abelian and `∆_X`
holds `δ = s₀ s₁ s₀ s₁ ≠ 1`): the conjugate `s₀ δ s₀⁻¹` lies in `∆_X`.
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
the sentence after Definition 2.14 and 'Variants' paragraph, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem b2_conj_memX :
    e2 (h2 0) * e2 (h2 0 * h2 1 * h2 0 * h2 1) * (e2 (h2 0))⁻¹ ∈
      b2.coordinateStabilizerX.subgroupOf b2.exchangeStabilizer :=
  b2.normal_coordinateStabilizerX.conj_mem _
    (Subgroup.mem_subgroupOf.2 (Subgroup.mem_inf.1 e2_rot_mem.1).2) _

/-- Application of `normal_coordinateStabilizer` at `b2`: the conjugate `s₀ δ s₀⁻¹` of
`δ = s₀ s₁ s₀ s₁ ∈ ∆` lies in `∆`, and it differs from `δ` (the conjugation is not trivial here).
See more: V.V. Fock, A.B. Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.4,
the sentence after Definition 2.14, pdf p. 22.
Catalogue: qt-def-a-and-x-variants-of-and-the-cluster-complex. -/
theorem b2_conj_mem :
    e2 (h2 0) * e2 (h2 0 * h2 1 * h2 0 * h2 1) * (e2 (h2 0))⁻¹ ∈
      b2.coordinateStabilizer.subgroupOf b2.exchangeStabilizer ∧
    e2 (h2 0) * e2 (h2 0 * h2 1 * h2 0 * h2 1) * (e2 (h2 0))⁻¹ ≠
      e2 (h2 0 * h2 1 * h2 0 * h2 1) := by
  refine ⟨b2.normal_coordinateStabilizer.conj_mem _
    (Subgroup.mem_subgroupOf.2 e2_rot_mem.1) _, fun h => ?_⟩
  have hs : h2 0 * h2 0 = 1 := by
    rw [h2, ← CoxeterMatrix.toCoxeterSystem_simple]
    exact CoxeterSystem.simple_mul_simple_self _ _
  have hv : ((e2 (h2 0) : Equiv.Perm b2.Vertex))⁻¹ (b2.vertex 1 0) = b2.vertex (h2 0) 0 := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    change b2.vertex 1 0 = leftMul b2 (h2 0) (b2.vertex (h2 0) 0)
    rw [leftMul_vertex, hs]
  have e := congrArg (fun d : b2.exchangeStabilizer =>
    (d : Equiv.Perm b2.Vertex) (b2.vertex 1 0)) h
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply] at e
  rw [hv] at e
  change leftMul b2 (h2 0) (leftMul b2 _ (b2.vertex (h2 0) 0)) =
    leftMul b2 _ (b2.vertex 1 0) at e
  rw [leftMul_vertex, leftMul_vertex, leftMul_vertex, mul_one, vertex_eq_vertex_iff] at e
  have hinv : ∀ i, (h2 i)⁻¹ = h2 i := fun i =>
    b2.mutationCoxeterMatrix.toCoxeterSystem.inv_simple _
  have hw : (h2 0 * (h2 0 * h2 1 * h2 0 * h2 1 * h2 0))⁻¹ * (h2 0 * h2 1 * h2 0 * h2 1) =
      h2 0 * h2 1 * h2 0 * h2 1 * h2 0 * h2 1 * h2 0 * h2 1 := by
    simp only [mul_inv_rev, hinv, mul_assoc]
    simp only [← mul_assoc, hs, one_mul]
  rw [hw] at e
  refine not_mem_vertexStabilizer_zero ?_ e
  simp only [normalForm, map_mul, Equiv.Perm.mul_apply, wordAction_simple_eq]
  simp [wordPerm, wordStep]

end ClusterEnsemble.NormalitySanity
