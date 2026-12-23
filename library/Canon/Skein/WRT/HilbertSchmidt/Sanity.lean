import Canon.Skein.WRT.HilbertSchmidt

noncomputable section

open CategoryTheory Module LinearMap Skein

namespace HilbertSchmidtSanity

/-- The identity of a nonzero finite-dimensional Hermitian space has `‖id‖_HS = 1`. -/
theorem normalizedHSNorm_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] :
    normalizedHSNorm (LinearMap.id : E →ₗ[ℂ] E) = 1 := by
  have h : (finrank ℂ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  simp [normalizedHSNorm, h]

/-- Degenerate case: on the zero space every operator has `‖T‖_HS = 0`. -/
theorem normalizedHSNorm_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Subsingleton E] (T : E →ₗ[ℂ] E) :
    normalizedHSNorm T = 0 := by
  simp [normalizedHSNorm, finrank_zero_of_subsingleton]

/-- On the line `ℂ`, the scalar operator `c` has `‖c‖_HS = |c|` (so `‖2i‖_HS = 2`): the norm is
homogeneous of degree one and uses `T*`, not `T`. -/
theorem normalizedHSNorm_smul_id (c : ℂ) :
    normalizedHSNorm (c • LinearMap.id : ℂ →ₗ[ℂ] ℂ) = ‖c‖ := by
  have h : trace ℂ ℂ ((c • LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∘ₗ adjoint (c • LinearMap.id)) =
      (‖c‖ ^ 2 : ℝ) := by
    rw [map_smulₛₗ, adjoint_id, smul_comp, comp_smul, id_comp, smul_smul, map_smul, trace_id,
      finrank_self, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp
  rw [normalizedHSNorm, h, finrank_self, Complex.ofReal_re, Nat.cast_one, inv_one, one_mul,
    Real.sqrt_sq (norm_nonneg c)]

/-- The constant line `V_k = ℂ`. -/
abbrev lineFamily : ℕ → Type := fun _ => ℂ

/-- The identity sequence `T_k = id` on `V_k = ℂ`. -/
def idSeq : (k : ℕ) → lineFamily k →ₗ[ℂ] lineFamily k := fun _ => LinearMap.id

/-- The identity sequence has bounded Hilbert–Schmidt norm: it lies in `O(0)`. -/
theorem idSeq_mem_zero : idSeq ∈ hsFiltration lineFamily 0 :=
  ⟨1, fun k _ => by
    have := normalizedHSNorm_smul_id 1
    rw [one_smul] at this
    simp [idSeq, this]⟩

/-- Non-instance: the identity sequence does not decay, so it is not in `O(1)`. -/
theorem idSeq_not_mem_one : idSeq ∉ hsFiltration lineFamily 1 := by
  rintro ⟨C, hC⟩
  have h1 : normalizedHSNorm (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = 1 := by
    simpa using normalizedHSNorm_smul_id 1
  have hk := hC (⌈C⌉₊ + 2) (by omega)
  simp only [idSeq, h1, pow_one] at hk
  have hpos : (0 : ℝ) < ((⌈C⌉₊ + 2 : ℕ) : ℝ) := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at hk
  have : C < ((⌈C⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil C]
  linarith

/-- The sequence `T_k = k⁻¹ · id` on `V_k = ℂ` lies in `O(1)`. -/
theorem invSeq_mem_one :
    (fun k => ((k : ℂ)⁻¹ • LinearMap.id : lineFamily k →ₗ[ℂ] lineFamily k)) ∈
      hsFiltration lineFamily 1 :=
  ⟨1, fun k _ => by
    rw [normalizedHSNorm_smul_id, norm_inv, Complex.norm_natCast, one_mul, pow_one]⟩

/-- The filtration is decreasing: `O(ℓ + 1) ⊆ O(ℓ)`. -/
theorem hsFiltration_succ_subset (V : ℕ → Type*) [∀ k, NormedAddCommGroup (V k)]
    [∀ k, InnerProductSpace ℂ (V k)] [∀ k, FiniteDimensional ℂ (V k)] (ℓ : ℕ) :
    hsFiltration V (ℓ + 1) ⊆ hsFiltration V ℓ := by
  rintro T ⟨C, hC⟩
  refine ⟨|C|, fun k hk => (hC k hk).trans ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  calc C * ((k : ℝ) ^ (ℓ + 1))⁻¹ ≤ |C| * ((k : ℝ) ^ (ℓ + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ((k : ℝ) ^ ℓ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_right₀ hk1 (Nat.le_succ ℓ))) (abs_nonneg C)

variable {X : Type} [TopologicalSpace X]

/-- The trivial pair `(X × ℂ², e₁ ∧ e₂)`: every path transports by the identity. -/
abbrev trivialBundle (X : Type) [TopologicalSpace X] : FlatSU2Bundle X :=
  (Functor.const _).obj (SingleObj.star _)

/-- The gauge transform of `E` by frame changes `g_x ∈ Aut(E_x)`: transport `g_x⁻¹ ≫ E(p) ≫ g_y`. -/
def gaugeTransform (E : FlatSU2Bundle X) (g : ∀ x, E.obj x ⟶ E.obj x) : FlatSU2Bundle X where
  obj := E.obj
  map {x y} p := inv (g x) ≫ E.map p ≫ g y
  map_id x := by simp
  map_comp p q := by simp

/-- A gauge transform of `(E, θ)` is the same point of `M(X)`: `M` is a set of isomorphism
classes, not of transport functors. -/
theorem gaugeTransform_eq (E : FlatSU2Bundle X) (g : ∀ x, E.obj x ⟶ E.obj x) :
    (Quotient.mk _ (gaugeTransform E g) : FlatSU2Moduli X) = Quotient.mk _ E :=
  Quotient.sound ⟨NatIso.ofComponents (fun x => (asIso (g x)).symm) fun p => by
    simp [gaugeTransform]⟩

/-- Every holonomy preserves the volume section: `det g_p = 1` (and `g_p` is unitary). -/
theorem holonomy_mem_specialUnitaryGroup (E : FlatSU2Bundle X) {x y : X} (p : Path x y) :
    E.holonomy p ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ (E.holonomy p).det = 1 :=
  Matrix.mem_specialUnitaryGroup_iff.1 (Subtype.property (E.map _))

/-- Transport along `p` then `q` is `g_q g_p` (matrices act on column vectors of the fibres). -/
theorem holonomy_trans (E : FlatSU2Bundle X) {x y z : X} (p : Path x y) (q : Path y z) :
    E.holonomy (p.trans q) = E.holonomy q * E.holonomy p := by
  have : (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.trans q)) :
      FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk z) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) := rfl
  rw [FlatSU2Bundle.holonomy, this, Functor.map_comp, SingleObj.comp_as_mul, Submonoid.coe_mul]
  rfl

/-- Degenerate case: over the empty space there is exactly one pair `(E, θ)` up to isomorphism. -/
theorem flatSU2Moduli_empty_subsingleton : ∀ a b : FlatSU2Moduli Empty, a = b := by
  rintro ⟨E⟩ ⟨F⟩
  exact Quotient.sound ⟨NatIso.ofComponents (fun x => isEmptyElim x.as)
    fun {x} _ _ => isEmptyElim x.as⟩

/-- Trivial holonomy along `C` gives `a_C = arccos 1 = 0`. -/
theorem traceAngle_trivial (C : C(Circle, X)) :
    traceAngle C (Quotient.mk _ (trivialBundle X)) = 0 := by
  simp [traceAngle, FlatSU2Bundle.holonomy, SingleObj.id_as_one, Matrix.trace_one]

/-- Test, in the form of the definition: if `E` has trivial holonomy `g_x = 1` around `C`, then
`a_C = arccos 1 = 0` (a hypothesis on the holonomy along `C` only, not on the whole bundle). -/
theorem traceAngle_of_holonomy_one (C : C(Circle, X)) (E : FlatSU2Bundle X)
    (h : E.holonomy (Canon.Skein.loopPath C) = 1) :
    traceAngle C (Quotient.mk _ E) = 0 := by
  simp only [traceAngle, Quotient.lift_mk, h, Matrix.trace_one]
  norm_num

/-- Holonomy `-1` around `C` gives `a_C = arccos(-1) = π`. -/
theorem traceAngle_of_holonomy_neg_one (C : C(Circle, X)) (E : FlatSU2Bundle X)
    (h : E.holonomy (Canon.Skein.loopPath C) = -1) :
    traceAngle C (Quotient.mk _ E) = Real.pi := by
  simp only [traceAngle, Quotient.lift_mk, h, Matrix.trace_neg, Matrix.trace_one]
  norm_num

/-- Holonomy of trace `1` (angle `π/3`, e.g. `diag(e^{iπ/3}, e^{-iπ/3})`) gives `a_C = π/3`: the
factor `½` is in the definition. -/
theorem traceAngle_of_trace_one (C : C(Circle, X)) (E : FlatSU2Bundle X)
    (h : (E.holonomy (Canon.Skein.loopPath C)).trace = 1) :
    traceAngle C (Quotient.mk _ E) = Real.pi / 3 := by
  simp only [traceAngle, Quotient.lift_mk, h, Complex.one_re]
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

end HilbertSchmidtSanity
