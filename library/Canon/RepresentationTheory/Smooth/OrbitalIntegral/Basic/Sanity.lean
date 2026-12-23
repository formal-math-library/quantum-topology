import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Classical
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Instances.Matrix

noncomputable section

open MeasureTheory Measure Polynomial

abbrev P3 := Equiv.Perm (Fin 3)

instance : TopologicalSpace P3 := ⊥
instance : DiscreteTopology P3 := ⟨rfl⟩
instance : MeasurableSpace P3 := ⊤
instance : BorelSpace P3 := ⟨borel_eq_top_of_discrete.symm⟩
instance : DiscreteMeasurableSpace P3 := ⟨fun _ => trivial⟩
instance : MeasurableMul P3 := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance (S : Subgroup P3) : Fintype S := Fintype.ofFinite _
instance (S : Subgroup P3) : DiscreteMeasurableSpace S := ⟨fun s => s.toFinite.measurableSet⟩
instance (S : Subgroup P3) : MeasurableMul S := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance (S : Subgroup P3) : Fintype (Quotient (QuotientGroup.rightRel S)) := Fintype.ofFinite _
instance (S : Subgroup P3) : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel S)) :=
  ⟨fun s => MeasurableSet.of_discrete (s := Quotient.mk _ ⁻¹' s)⟩

theorem isHaarMeasure_count (X : Type*) [Group X] [Finite X] [TopologicalSpace X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableMul X] :
    (count : Measure X).IsHaarMeasure :=
  { lt_top_of_isCompact := fun _ _ => measure_lt_top _ _
    toIsMulLeftInvariant := inferInstance
    open_pos := fun _ _ h => count_ne_zero_iff.2 h }

theorem integral_count_fin {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (φ : X → ℂ) : ∫ x, φ x ∂count = ∑ x, φ x := by
  rw [integral_fintype .of_finite]
  simp

/-- `S × (S \ X) ≃ X`, `(q, t) ↦ t · q.out`, for right cosets `S x`. -/
def rightCosetProdEquiv {X : Type*} [Group X] (S : Subgroup X) :
    Quotient (QuotientGroup.rightRel S) × S ≃ X :=
  Equiv.ofBijective (fun p => (p.2 : X) * p.1.out) <| by
    refine ⟨fun ⟨q₁, t₁⟩ ⟨q₂, t₂⟩ h => ?_, fun x => ?_⟩
    · have key : ∀ (q : Quotient (QuotientGroup.rightRel S)) (t : S),
          Quotient.mk _ ((t : X) * q.out) = q := fun q t => by
        conv_rhs => rw [← q.out_eq]
        refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
        simp [mul_inv_rev, S.inv_mem t.2]
      have hq : q₁ = q₂ := by rw [← key q₁ t₁, ← key q₂ t₂]; exact congr_arg _ h
      subst hq
      exact Prod.ext rfl (Subtype.ext (mul_right_cancel h))
    · let q : Quotient (QuotientGroup.rightRel S) := Quotient.mk _ x
      refine ⟨(q, ⟨x * q.out⁻¹, QuotientGroup.rightRel_apply.1 (Quotient.mk_out x)⟩), ?_⟩
      simp

/-- Weil's formula for counting measures on a finite group. -/
theorem sum_eq_sum_rightCoset {X : Type*} [Group X] [Fintype X] (S : Subgroup X) [Fintype S]
    [Fintype (Quotient (QuotientGroup.rightRel S))] (φ : X → ℂ) :
    ∑ x, φ x = ∑ q : Quotient (QuotientGroup.rightRel S), ∑ t : S, φ (t * q.out) := by
  rw [← Fintype.sum_prod_type', ← (rightCosetProdEquiv S).sum_comp]
  rfl

/-- Quotient Haar data on `S \ S₃` with all three measures counting measures. -/
def haarDataCount (S : Subgroup P3) : QuotientHaarData P3 S where
  dh := count
  isHaarMeasure_dh := isHaarMeasure_count P3
  dt := count
  isHaarMeasure_dt := isHaarMeasure_count _
  quot := count
  weil φ _ _ := by
    simp only [integral_count_fin]
    exact sum_eq_sum_rightCoset S φ

theorem orbitalIntegral_count {X : Type*} [MulAction P3 X] (S : Subgroup P3) (x : X)
    (f : X → ℂ) : (haarDataCount S).orbitalIntegral x f =
      ∑ q : Quotient (QuotientGroup.rightRel S), f (q.out⁻¹ • x) := by
  simp only [QuotientHaarData.orbitalIntegral, haarDataCount, integral_count_fin]

/-- For a `G`-fixed `x`, the sum over `G_x \ G` has one term. -/
theorem sum_quot_fixed {X : Type*} [MulAction P3 X] (x : X) (hx : ∀ g : P3, g • x = x)
    (f : X → ℂ) :
    ∑ q : Quotient (QuotientGroup.rightRel (MulAction.stabilizer P3 x)), f (q.out⁻¹ • x) =
      f x := by
  have : Subsingleton (Quotient (QuotientGroup.rightRel (MulAction.stabilizer P3 x))) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
      Quotient.sound (QuotientGroup.rightRel_apply.2 (MulAction.mem_stabilizer_iff.2 (hx _)))⟩
  rw [Fintype.sum_subsingleton _ (Quotient.mk _ 1), hx]

/-- `T2 = G_2 = {1, (0 1)}`, the stabiliser of `2 ∈ Fin 3`. -/
abbrev T2 : Subgroup P3 := MulAction.stabilizer P3 (2 : Fin 3)

theorem mem_T2 (g : P3) : g ∈ T2 ↔ g 2 = 2 := MulAction.mem_stabilizer_iff

/-- `Hg = H c` in `H \ S₃` iff `c g⁻¹ ∈ H`. -/
theorem mk_eq_mk_iff (H : Subgroup P3) (g c : P3) :
    (Quotient.mk _ g : Quotient (QuotientGroup.rightRel H)) = Quotient.mk _ c ↔ c * g⁻¹ ∈ H :=
  ⟨fun h => QuotientGroup.rightRel_apply.1 (Quotient.exact h),
    fun h => Quotient.sound (QuotientGroup.rightRel_apply.2 h)⟩

section Cartan

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The line `ℝ h`, an abelian Lie subalgebra. -/
def lineSubalgebra (h : L) : LieSubalgebra ℝ L :=
  { Submodule.span ℝ {h} with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
      simp only [smul_lie, lie_smul, lie_self, smul_zero]
      exact (Submodule.span ℝ {h}).zero_mem }

theorem mem_lineSubalgebra {h x : L} : x ∈ lineSubalgebra h ↔ ∃ t : ℝ, t • h = x :=
  Submodule.mem_span_singleton

instance (h : L) : IsLieAbelian (lineSubalgebra h) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  obtain ⟨s, rfl⟩ := mem_lineSubalgebra.1 hx
  obtain ⟨t, rfl⟩ := mem_lineSubalgebra.1 hy
  ext
  simp

/-- `ℝ h` is a Cartan subalgebra if `⁅x, h⁆ ∈ ℝ h` forces `x ∈ ℝ h`. -/
theorem isCartanSubalgebra_lineSubalgebra (h : L)
    (hn : ∀ x : L, (∃ t : ℝ, t • h = ⁅x, h⁆) → ∃ s : ℝ, s • h = x) :
    (lineSubalgebra h).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := le_antisymm (fun x hx => mem_lineSubalgebra.2 (hn x
    (mem_lineSubalgebra.1 ((LieSubalgebra.mem_normalizer_iff _ x).1 hx h
      (mem_lineSubalgebra.2 ⟨1, one_smul _ _⟩))))) (LieSubalgebra.le_normalizer _)

end Cartan

/-- `sl₂(ℝ)`. -/
abbrev Sl2 := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

theorem Sl2.trace_eq (x : Sl2) : (x : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
    (x : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by
  have := x.2
  rw [← Matrix.trace_fin_two]
  exact this

/-- `H = diag(1, -1)`, spanning the split Cartan subalgebra. -/
def Sl2.split : Sl2 := ⟨!![1, 0; 0, -1], LinearMap.mem_ker.2 <| by
  simp [Matrix.trace_fin_two]⟩

/-- `J = !![0, 1; -1, 0]`, spanning the elliptic (compact) Cartan subalgebra `so₂`. -/
def Sl2.elliptic : Sl2 := ⟨!![0, 1; -1, 0], LinearMap.mem_ker.2 <| by
  simp [Matrix.trace_fin_two]⟩

theorem Sl2.ext_iff' {x y : Sl2} : x = y ↔ ∀ i j, (x : Matrix (Fin 2) (Fin 2) ℝ) i j =
    (y : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rw [Subtype.ext_iff, Matrix.ext_iff]

/-- The split line `ℝ diag(1, -1)` of `sl₂(ℝ)` is a Cartan
subalgebra. -/
theorem isCartanSubalgebra_split : (lineSubalgebra Sl2.split).IsCartanSubalgebra := by
  refine isCartanSubalgebra_lineSubalgebra _ fun x ⟨t, ht⟩ => ⟨x.1 0 0, ?_⟩
  have htr := Sl2.trace_eq x
  rw [Sl2.ext_iff'] at ht ⊢
  have h01 := ht 0 1; have h10 := ht 1 0; have h00 := ht 0 0
  simp [Sl2.split, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vecMul, dotProduct]
    at h01 h10 h00
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Sl2.split] <;> linarith

/-- The elliptic line `ℝ !![0, 1; -1, 0]` of `sl₂(ℝ)` is a
Cartan subalgebra (not split: `J² = -1`). -/
theorem isCartanSubalgebra_elliptic : (lineSubalgebra Sl2.elliptic).IsCartanSubalgebra := by
  refine isCartanSubalgebra_lineSubalgebra _ fun x ⟨t, ht⟩ => ⟨x.1 0 1, ?_⟩
  have htr := Sl2.trace_eq x
  rw [Sl2.ext_iff'] at ht ⊢
  have h01 := ht 0 1; have h10 := ht 1 0; have h00 := ht 0 0; have h11 := ht 1 1
  simp [Sl2.elliptic, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vecMul, dotProduct]
    at h01 h10 h00 h11
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Sl2.elliptic] <;> linarith

instance : MulAction P3 ℝ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

instance : MulAction (Multiplicative ℤ) ℝ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem ad_real (x : ℝ) : LieAlgebra.ad ℝ ℝ x = 0 :=
  LinearMap.ext fun y => by
    rw [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, mul_comm, sub_self]; rfl

theorem charpoly_ad_real (x : ℝ) : (LieAlgebra.ad ℝ ℝ x).charpoly = X := by
  rw [ad_real, LinearMap.charpoly_zero, Module.finrank_self, pow_one]

theorem rank_real : LieAlgebra.rank ℝ ℝ = 1 := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular ℝ ℝ
  rw [LieAlgebra.isRegular_def, charpoly_ad_real] at hx
  by_contra h
  exact hx (coeff_X_of_ne_one h)

/-- The `2`-dimensional non-abelian Lie algebra `Aff = ℝ²` with `[x, y] = y`. -/
def Aff := ℝ × ℝ

instance : AddCommGroup Aff := inferInstanceAs (AddCommGroup (ℝ × ℝ))
instance : Module ℝ Aff := inferInstanceAs (Module ℝ (ℝ × ℝ))
instance : Module.Finite ℝ Aff := inferInstanceAs (Module.Finite ℝ (ℝ × ℝ))
instance : Module.Free ℝ Aff := inferInstanceAs (Module.Free ℝ (ℝ × ℝ))

/-- `Aff` as `ℝ × ℝ`. -/
def Aff.mk (a b : ℝ) : Aff := (a, b)

instance : Bracket Aff Aff :=
  ⟨fun u v => ((0 : ℝ), (u : ℝ × ℝ).1 * (v : ℝ × ℝ).2 - (v : ℝ × ℝ).1 * (u : ℝ × ℝ).2)⟩

theorem Aff.lie_def (u v : Aff) : ⁅u, v⁆ =
    ((0 : ℝ), (u : ℝ × ℝ).1 * (v : ℝ × ℝ).2 - (v : ℝ × ℝ).1 * (u : ℝ × ℝ).2) := rfl

theorem Aff.ext {u v : Aff} (h1 : (u : ℝ × ℝ).1 = (v : ℝ × ℝ).1)
    (h2 : (u : ℝ × ℝ).2 = (v : ℝ × ℝ).2) : u = v := Prod.ext h1 h2

instance : LieRing Aff where
  add_lie x y z := Aff.ext (add_zero 0).symm <| by
    change _ = (_ : ℝ) + _; simp only [Aff.lie_def]; change (x.1 + y.1) * _ - _ * (x.2 + y.2) = _
    ring
  lie_add x y z := Aff.ext (add_zero 0).symm <| by
    change _ = (_ : ℝ) + _; simp only [Aff.lie_def]; change _ * (y.2 + z.2) - (y.1 + z.1) * _ = _
    ring
  lie_self x := Aff.ext rfl <| by simp only [Aff.lie_def]; exact sub_self _
  leibniz_lie x y z := Aff.ext (add_zero 0).symm <| by
    show (x.1 * (y.1 * z.2 - z.1 * y.2) - 0 * x.2 : ℝ) =
      (0 * z.2 - z.1 * (x.1 * y.2 - y.1 * x.2)) + (y.1 * (x.1 * z.2 - z.1 * x.2) - 0 * y.2)
    ring

instance : LieAlgebra ℝ Aff where
  lie_smul t x y := Aff.ext (mul_zero t).symm <| by
    simp only [Aff.lie_def]; change _ * (t * y.2) - (t * y.1) * _ = t * _; ring

/-- The basis `x = (1, 0)`, `y = (0, 1)` of `Aff`. -/
def Aff.basis : Module.Basis (Fin 2) ℝ Aff := Module.Basis.finTwoProd ℝ

theorem Aff.basis_zero : Aff.basis 0 = Aff.mk 1 0 := Module.Basis.finTwoProd_zero ℝ
theorem Aff.basis_one : Aff.basis 1 = Aff.mk 0 1 := Module.Basis.finTwoProd_one ℝ
theorem Aff.basis_repr (u : Aff) : ⇑(Aff.basis.repr u) = ![(u : ℝ × ℝ).1, (u : ℝ × ℝ).2] := rfl

theorem Aff.ad_mk (a b : ℝ) :
    LinearMap.toMatrix Aff.basis Aff.basis (LieAlgebra.ad ℝ Aff (Aff.mk a b)) =
      !![0, 0; -b, a] := by
  ext i j
  rw [LinearMap.toMatrix_apply, Aff.basis_repr, LieAlgebra.ad_apply]
  fin_cases i <;> fin_cases j
  · show ((⁅Aff.mk a b, Aff.basis 0⁆ : Aff) : ℝ × ℝ).1 = 0
    rfl
  · show ((⁅Aff.mk a b, Aff.basis 1⁆ : Aff) : ℝ × ℝ).1 = 0
    rfl
  · show ((⁅Aff.mk a b, Aff.basis 0⁆ : Aff) : ℝ × ℝ).2 = -b
    rw [Aff.basis_zero, Aff.lie_def]
    show a * 0 - 1 * b = -b
    ring
  · show ((⁅Aff.mk a b, Aff.basis 1⁆ : Aff) : ℝ × ℝ).2 = a
    rw [Aff.basis_one, Aff.lie_def]
    show a * 1 - 0 * b = a
    ring

theorem Aff.charpoly_ad (a b : ℝ) :
    (LieAlgebra.ad ℝ Aff (Aff.mk a b)).charpoly = X ^ 2 - C a * X := by
  rw [← LinearMap.charpoly_toMatrix _ Aff.basis, Aff.ad_mk, Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

theorem Aff.rank : LieAlgebra.rank ℝ Aff = 1 := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular ℝ Aff
  have h1 := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad ℝ (x := Aff.mk 1 0)
  rw [Aff.charpoly_ad] at h1
  have h2 : (X ^ 2 - C (1 : ℝ) * X).natTrailingDegree ≤ 1 :=
    natTrailingDegree_le_of_ne_zero (by simp [coeff_X])
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = Aff.mk a b := ⟨x.1, x.2, rfl⟩
  rw [LieAlgebra.isRegular_def, Aff.charpoly_ad] at hx
  have h3 : LieAlgebra.rank ℝ Aff ≤ 1 := h1.trans h2
  interval_cases h : LieAlgebra.rank ℝ Aff
  · simp at hx
  · rfl

instance : MulAction P3 Aff where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Degenerate case: on an abelian (toral) Lie algebra there are no roots, so `D ≡ 1` (the empty
product), not `det(ad X) = 0`. -/
theorem weylDiscriminant_real (x : ℝ) : LieAlgebra.weylDiscriminant ℝ x = 1 := by
  rw [LieAlgebra.weylDiscriminant, charpoly_ad_real, rank_real, coeff_X_one]

/-- `D(a x + b y) = -a`: `det(t - ad) = t (t - a)`, rank `1`. -/
theorem weylDiscriminant_aff (a b : ℝ) : LieAlgebra.weylDiscriminant ℝ (Aff.mk a b) = -a := by
  rw [LieAlgebra.weylDiscriminant, Aff.charpoly_ad, Aff.rank]
  simp

/-- `Multiplicative ℤ` is infinite. -/
instance : Infinite (Multiplicative ℤ) :=
  Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective

/-- Non-instance: the discrete split torus `T = ℤ` is not elliptic modulo a trivial split
component, since `T/1` is not compact. -/
theorem not_isEllipticIn_top_bot :
    ¬(⊤ : Subgroup (Multiplicative ℤ)).IsEllipticIn ⊤ ⊥ := by
  rintro ⟨-, -, hc⟩
  let F : (⊤ : Subgroup (Multiplicative ℤ)) ⧸ (⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤ →
      Multiplicative ℤ :=
    Quotient.lift (fun t => (t : Multiplicative ℤ)) fun a b h => by
      have h' := QuotientGroup.leftRel_apply.1 h
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot, Subgroup.coe_mul, Subgroup.coe_inv] at h'
      exact inv_mul_eq_one.1 h'
  have hF : Continuous F := continuous_subtype_val.quotient_lift _
  have hsurj : Function.Surjective F := fun g => ⟨QuotientGroup.mk ⟨g, trivial⟩, rfl⟩
  have : CompactSpace (Multiplicative ℤ) :=
    ⟨by rw [← hsurj.range_eq]; exact isCompact_range hF⟩
  have := finite_of_compact_of_discrete (X := Multiplicative ℤ)
  exact not_finite (Multiplicative ℤ)

/-- A split torus is elliptic modulo its own split component (`T = A_T`, `T/A_T = 1`). -/
theorem isEllipticIn_top_top : (⊤ : Subgroup (Multiplicative ℤ)).IsEllipticIn ⊤ ⊤ := by
  refine ⟨le_rfl, le_rfl, ⟨?_⟩⟩
  have : Subsingleton ((⊤ : Subgroup (Multiplicative ℤ)) ⧸
      (⊤ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
      Quotient.sound (QuotientGroup.leftRel_apply.2 (by simp))⟩
  exact Set.subsingleton_of_subsingleton.isCompact

/-- Every subgroup of the finite group `S₃` is elliptic in `⊤` modulo `⊥`. -/
theorem isEllipticIn_P3 (T : Subgroup P3) : T.IsEllipticIn ⊤ ⊥ :=
  ⟨le_top, bot_le, inferInstance⟩

/-- `OrbitalT1 = G_1 = {1, (0 2)}`, conjugate to `T2` by `(1 2)`. -/
abbrev OrbitalT1 : Subgroup P3 := MulAction.stabilizer P3 (1 : Fin 3)

theorem T1_eq_map : OrbitalT1 = T2.map (MulAut.conj (Equiv.swap 1 2)).toMonoidHom := by
  rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  rfl

theorem T2_eq_map : T2 = OrbitalT1.map (MulAut.conj (Equiv.swap 1 2)).toMonoidHom := by
  rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  rfl

theorem T2_eq_map_one : T2 = T2.map (MulAut.conj (1 : P3)).toMonoidHom := by
  rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj, one_smul]

theorem T1_ne_T2 : OrbitalT1 ≠ T2 := fun h => by
  have : Equiv.swap (0 : Fin 3) 1 ∈ T2 := (mem_T2 _).2 (by decide)
  rw [← h, MulAction.mem_stabilizer_iff] at this
  exact absurd this (by decide)

/-- `{T2}` is a set `T_G` of representatives: `OrbitalT1` and `T2` are conjugate. -/
theorem isEllipticTorusReps_single :
    Subgroup.IsEllipticTorusReps {T2, OrbitalT1} ⊤ ⊥ {T2} := by
  refine ⟨fun T hT => ⟨by rw [Set.mem_singleton_iff.1 hT]; exact Or.inl rfl,
    isEllipticIn_P3 T⟩, fun T hT _ => ?_⟩
  refine ⟨⟨T2, rfl⟩, ?_, fun T' _ => Subtype.ext (Set.mem_singleton_iff.1 T'.2)⟩
  rcases hT with rfl | rfl
  · exact ⟨1, trivial, T2_eq_map_one⟩
  · exact ⟨Equiv.swap 1 2, trivial, T2_eq_map⟩

/-- Non-instance: `{T2, OrbitalT1}` contains two conjugate tori, so it is not a set of
representatives. -/
theorem not_isEllipticTorusReps_pair :
    ¬Subgroup.IsEllipticTorusReps {T2, OrbitalT1} ⊤ ⊥ {T2, OrbitalT1} := by
  rintro ⟨-, h⟩
  obtain ⟨T', -, huniq⟩ := h T2 (Or.inl rfl) (isEllipticIn_P3 T2)
  have e2 := huniq ⟨T2, Or.inl rfl⟩ ⟨1, trivial, T2_eq_map_one⟩
  have e1 := huniq ⟨OrbitalT1, Or.inr rfl⟩ ⟨Equiv.swap 1 2, trivial, T1_eq_map⟩
  exact T1_ne_T2 (congrArg Subtype.val (e1.trans e2.symm))

/-- `T2 = {1, (0 1)}` is self-normalising in `S₃`, so `n^G_{T2} = 1` (its index in `S₃` is `3`). -/
theorem weylGroupCard_T2 : T2.weylGroupCard ⊤ = 1 := by
  refine Subgroup.relIndex_eq_one.2 fun g hg => ?_
  have hn := Subgroup.mem_normalizer_iff.1 (Subgroup.mem_inf.1 hg).2 (Equiv.swap 0 1)
  have hs : Equiv.swap (0 : Fin 3) 1 ∈ T2 := (mem_T2 _).2 (by decide)
  have key : ∀ g : P3, (g * Equiv.swap (0 : Fin 3) 1 * g⁻¹ : P3) 2 = 2 → g 2 = 2 := by decide
  exact (mem_T2 g).2 (key g ((mem_T2 _).1 (hn.1 hs)))

/-- The trivial torus in the trivial Levi: `n^1_1 = 1` (not `|N_G(1)/1| = 6`). -/
theorem weylGroupCard_bot_bot : (⊥ : Subgroup P3).weylGroupCard ⊥ = 1 :=
  Subgroup.relIndex_eq_one.2 inf_le_left

/-- The trivial torus of `S₃`: `n^G_1 = |S₃| = 6`. -/
theorem weylGroupCard_bot_top : (⊥ : Subgroup P3).weylGroupCard ⊤ = 6 := by
  rw [Subgroup.weylGroupCard, Subgroup.relIndex_bot_left, Subgroup.normalizer_eq_top, inf_top_eq,
    Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- Every element of the abelian `ℝ` is regular with centraliser `S₃`, compact: `𝔤_e = 𝔤`. -/
theorem ellipticLocus_real : LieAlgebra.ellipticLocus ℝ P3 (L := ℝ) ⊥ = Set.univ :=
  Set.eq_univ_of_forall fun x =>
    ⟨by
      rw [LieAlgebra.isRegular_def]
      exact fun h => one_ne_zero ((weylDiscriminant_real x).symm.trans h),
      isEllipticIn_P3 _⟩

/-- Non-instance: for the discrete split torus `ℤ` acting trivially on `ℝ` with `A = 1`, no
element is elliptic (its centraliser `ℤ` is not compact modulo `A`). -/
theorem ellipticLocus_mulZ : LieAlgebra.ellipticLocus ℝ (Multiplicative ℤ) (L := ℝ) ⊥ = ∅ :=
  Set.subset_empty_iff.1 fun x hx => by
    have hs : MulAction.stabilizer (Multiplicative ℤ) x = ⊤ :=
      (Subgroup.eq_top_iff' _).2 fun _ => MulAction.mem_stabilizer_iff.2 rfl
    exact not_isEllipticIn_top_bot (hs ▸ hx.2)

/-- Non-instance: `0 ∈ Aff` has compact centraliser `S₃` but is not regular (`D(0) = 0`), so it is
not elliptic. -/
theorem zero_not_mem_ellipticLocus_aff : (0 : Aff) ∉ LieAlgebra.ellipticLocus ℝ P3 ⊥ :=
  fun h => h.1 ((weylDiscriminant_aff 0 0).trans neg_zero)

instance : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)

instance : BorelSpace (Multiplicative ℝ) := inferInstanceAs (BorelSpace ℝ)

theorem measurable_ofAdd : Measurable (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) :=
  fun _ hs => hs

/-- `ofAdd : ℝ ≃ₜ Multiplicative ℝ`. -/
def ofAddHomeo : ℝ ≃ₜ Multiplicative ℝ where
  toEquiv := Multiplicative.ofAdd
  continuous_toFun := continuous_ofAdd
  continuous_invFun := continuous_toAdd

/-- The chart `X ↦ ofAdd X` at `1`. -/
def chart : OpenPartialHomeomorph ℝ (Multiplicative ℝ) := ofAddHomeo.toOpenPartialHomeomorph

/-- The chart `X ↦ ofAdd (X + 1)`, based at `ofAdd 1 ≠ 1`. -/
def shiftChart : OpenPartialHomeomorph ℝ (Multiplicative ℝ) :=
  ((Homeomorph.addRight (1 : ℝ)).trans ofAddHomeo).toOpenPartialHomeomorph

/-- Lebesgue measure on `Multiplicative ℝ`. -/
def dg : Measure (Multiplicative ℝ) := volume.map Multiplicative.ofAdd

theorem coe_chart : ⇑chart = Multiplicative.ofAdd := rfl

/-- Lebesgue measure on `G = Multiplicative ℝ` is compatible with Lebesgue measure on `𝔤 = ℝ`
for the chart `ofAdd`. -/
theorem isCompatibleHaar_dg : dg.IsCompatibleHaar chart volume := by
  refine ⟨ofAdd_zero, Set.univ, isOpen_univ, trivial, fun _ _ => trivial, ?_⟩
  rw [Set.image_univ_of_surjective (f := ⇑chart) Multiplicative.ofAdd.surjective,
    Measure.restrict_univ, Measure.restrict_univ]
  rfl

/-- Non-instance: a chart not based at `1` (here `X ↦ ofAdd (X + 1)`) gives no compatibility,
although it carries Lebesgue measure to Lebesgue measure. -/
theorem not_isCompatibleHaar_shift : ¬dg.IsCompatibleHaar shiftChart volume := by
  rintro ⟨h, -⟩
  have h2 : Multiplicative.ofAdd ((0 : ℝ) + 1) = 1 := h
  have h3 : (0 : ℝ) + 1 = 0 := ofAdd_eq_one.1 h2
  norm_num at h3

/-- Non-instance on the measure equation (the chart `ofAdd` is based at `1`): `2 · dg` is not
compatible with Lebesgue measure, since on a ball `(-ε, ε) ⊆ U` the two sides are `4ε` and `2ε`. -/
theorem not_isCompatibleHaar_two : ¬((2 : ENNReal) • dg).IsCompatibleHaar chart volume := by
  rintro ⟨-, U, hU, h0, -, h⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  let T : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Metric.ball 0 ε
  have hT : MeasurableSet T := measurableSet_ball
  have hpre : Multiplicative.ofAdd ⁻¹' (T ∩ chart '' U) = Metric.ball 0 ε := by
    rw [Set.preimage_inter, coe_chart, Set.preimage_image_eq U Multiplicative.ofAdd.injective]
    exact Set.inter_eq_left.2 hball
  have key := congrArg (fun μ : Measure (Multiplicative ℝ) => μ T) h
  have hT' : Multiplicative.ofAdd ⁻¹' T = Metric.ball 0 ε := rfl
  have hm : MeasurableSet (T ∩ chart '' U) := hT.inter (ofAddHomeo.isOpenMap U hU).measurableSet
  rw [Measure.restrict_apply hT, Measure.smul_apply, dg, Measure.map_apply measurable_ofAdd hm,
    hpre, coe_chart, Measure.map_apply measurable_ofAdd hT, Measure.restrict_apply
    (by exact measurableSet_ball), hT', Set.inter_eq_left.2 hball, smul_eq_mul] at key
  have hv : volume (Metric.ball (0 : ℝ) ε) ≠ 0 := by simp [Real.volume_ball, hε]
  have hv' : volume (Metric.ball (0 : ℝ) ε) ≠ ⊤ := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  exact hv (by simpa [two_mul, hv'] using key)

/-- `O_2(1_{2}) = 1` for `S₃` on `Fin 3`: the orbit of `2` meets `{2}` once. Integrating over `S₃`
instead of `G_2 \ S₃` gives `|G_2| = 2`; `f(X) vol(G_2 \ S₃)` gives `3`. -/
theorem orbitalIntegral_indicator :
    (haarDataCount T2).orbitalIntegral (2 : Fin 3) (({2} : Set (Fin 3)).indicator 1) = 1 := by
  have key : ∀ q : Quotient (QuotientGroup.rightRel T2),
      ({2} : Set (Fin 3)).indicator (1 : Fin 3 → ℂ) (q.out⁻¹ • 2) =
        if q = Quotient.mk _ 1 then 1 else 0 := by
    intro q
    have h : q = Quotient.mk _ 1 ↔ q.out⁻¹ • (2 : Fin 3) = 2 := by
      conv_lhs => rw [← q.out_eq]
      rw [mk_eq_mk_iff, one_mul]
      exact MulAction.mem_stabilizer_iff
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, h]
  rw [orbitalIntegral_count]
  simp only [key]
  simp

/-- `µ_{S+Y}(f) = f(S + Y)` when `G` fixes `S + Y` (one-point orbit), not `f(S)`. -/
theorem jordanOrbitalIntegral_fixed (S Y : ℝ) (f : ℝ → ℂ) :
    QuotientHaarData.jordanOrbitalIntegral S Y (haarDataCount _) f = f (S + Y) := by
  rw [QuotientHaarData.jordanOrbitalIntegral, orbitalIntegral_count]
  exact sum_quot_fixed (S + Y) (fun _ => rfl) f

/-- `µ_{1+1}(1_{2}) = 1` for `S₃` on `Fin 3`, the orbit of `1 + 1 = 2` counted once. -/
theorem jordanOrbitalIntegral_fin :
    QuotientHaarData.jordanOrbitalIntegral (1 : Fin 3) 1 (haarDataCount _)
      (({2} : Set (Fin 3)).indicator 1) = 1 :=
  orbitalIntegral_indicator

/-- `O_Y(1_{2}) = 1` for every `Y ∈ Fin 3` with `𝒯 = {G_2}`: `O_Y` is computed at the conjugate
`X = 2` of `Y`, not at `Y` itself (whose centraliser is not in `𝒯` unless `Y = 2`). -/
theorem regularSemisimpleOrbitalIntegral_fin (Y : Fin 3) :
    MulAction.regularSemisimpleOrbitalIntegral ({T2} : Set (Subgroup P3))
      (fun T => haarDataCount T) Y (({2} : Set (Fin 3)).indicator 1) = 1 := by
  have h : ∃ (T : ({T2} : Set (Subgroup P3))) (g : P3),
      MulAction.stabilizer P3 (g • Y) = T :=
    ⟨⟨T2, rfl⟩, Equiv.swap Y 2, by rw [Equiv.Perm.smul_def, Equiv.swap_apply_left]⟩
  rw [MulAction.regularSemisimpleOrbitalIntegral, dif_pos h]
  have hT : ((h.choose : ({T2} : Set (Subgroup P3))) : Subgroup P3) = T2 := h.choose.2
  have hg := h.choose_spec.choose_spec
  have hX : h.choose_spec.choose • Y = 2 := by
    replace hg := hg.trans hT
    have hs : Equiv.swap (0 : Fin 3) 1 ∈ MulAction.stabilizer P3 (h.choose_spec.choose • Y) :=
      by rw [hg]; exact (mem_T2 _).2 (by decide)
    rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def] at hs
    have key : ∀ x : Fin 3, Equiv.swap 0 1 x = x → x = 2 := by decide
    exact key _ hs
  have gen : ∀ (S : Subgroup P3) (x : Fin 3), S = T2 → x = 2 →
      (haarDataCount S).orbitalIntegral x (({2} : Set (Fin 3)).indicator 1) = 1 := by
    rintro S x rfl rfl
    exact orbitalIntegral_indicator
  exact gen _ _ hT hX

section GL2

open Matrix

/-- A `2 × 2` matrix commutes with `diag(a, b)`, `a ≠ b`, iff it is diagonal. -/
theorem mul_diagonal_comm_iff {K : Type*} [Field K] {a b : K} (hab : a ≠ b)
    (g : Matrix (Fin 2) (Fin 2) K) :
    g * diagonal ![a, b] = diagonal ![a, b] * g ↔ g 0 1 = 0 ∧ g 1 0 = 0 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [mul_diagonal, diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h10
    rw [mul_comm a (g 0 1), mul_eq_mul_left_iff] at h01
    rw [mul_comm b (g 1 0), mul_eq_mul_left_iff] at h10
    exact ⟨h01.resolve_left hab.symm, h10.resolve_left hab⟩
  · rintro ⟨h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, mul_comm]

variable (p : ℕ) [Fact p.Prime]

/-- The Borel σ-algebra on `GL₂(ℚ_p)` (Mathlib's default is the comap along `Units.val`). -/
instance (priority := high) measurableSpaceGL2 : MeasurableSpace (GL (Fin 2) ℚ_[p]) := borel _

instance : BorelSpace (GL (Fin 2) ℚ_[p]) := ⟨rfl⟩

/-- `gl₂(ℚ_p)`, a synonym of the matrices carrying `Ad` in place of left multiplication. -/
def Gl2Lie := Matrix (Fin 2) (Fin 2) ℚ_[p]

/-- A matrix as an element of `gl₂(ℚ_p)`. -/
def Gl2Lie.ofMat {p : ℕ} [Fact p.Prime] (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) : Gl2Lie p := M

/-- The matrix of an element of `gl₂(ℚ_p)`. -/
def Gl2Lie.mat {p : ℕ} [Fact p.Prime] (X : Gl2Lie p) : Matrix (Fin 2) (Fin 2) ℚ_[p] := X

/-- `Ad : g • X = g X g⁻¹`, so `g⁻¹ • X = g⁻¹ X g`. -/
instance : MulAction (GL (Fin 2) ℚ_[p]) (Gl2Lie p) where
  smul g X := Gl2Lie.ofMat (g * X.mat * (g⁻¹ : GL (Fin 2) ℚ_[p]))
  one_smul X := by
    show (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) * X.mat * ((1⁻¹ : GL (Fin 2) ℚ_[p]) : _) = X.mat
    rw [inv_one, Units.val_one, Matrix.mul_one, Matrix.one_mul]
  mul_smul g h X := by
    show ((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) * X.mat * ((g * h)⁻¹ : _) =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * (h * X.mat * (h⁻¹ : GL (Fin 2) ℚ_[p])) * (g⁻¹ : _)
    simp [Matrix.mul_assoc]

theorem Gl2Lie.smul_def (g : GL (Fin 2) ℚ_[p]) (X : Gl2Lie p) :
    (g • X).mat = g * X.mat * (g⁻¹ : GL (Fin 2) ℚ_[p]) := rfl

theorem Gl2Lie.ext {p : ℕ} [Fact p.Prime] {X Z : Gl2Lie p} (h : X.mat = Z.mat) : X = Z := h

/-- `diag(a, b) ∈ gl₂(ℚ_p)`. -/
def Gl2Lie.diag (a b : ℚ_[p]) : Gl2Lie p := Gl2Lie.ofMat (diagonal ![a, b])

theorem Gl2Lie.diag_mat (a b : ℚ_[p]) : (Gl2Lie.diag p a b).mat = diagonal ![a, b] := rfl

theorem Gl2Lie.smul_eq_iff (g : GL (Fin 2) ℚ_[p]) (X Z : Gl2Lie p) :
    g • X = Z ↔ (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * X.mat = Z.mat * g := by
  rw [← Units.mul_inv_eq_iff_eq_mul, ← Gl2Lie.smul_def]
  exact ⟨congrArg _, Gl2Lie.ext⟩

/-- The diagonal torus of `GL₂(ℚ_p)`. -/
def diagTorus : Subgroup (GL (Fin 2) ℚ_[p]) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 = 0}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, mul_apply, Fin.sum_univ_two] at hg hh ⊢
    simp [hg.1, hg.2, hh.1, hh.2]
  one_mem' := by simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, coe_units_inv, Matrix.inv_def, adjugate_fin_two] at hg ⊢
    simp [hg.1, hg.2]

/-- The centraliser in
`GL₂(ℚ_p)` of `diag(a, b)`, `a ≠ b`, is the diagonal torus. -/
theorem stabilizer_diag {a b : ℚ_[p]} (hab : a ≠ b) :
    MulAction.stabilizer (GL (Fin 2) ℚ_[p]) (Gl2Lie.diag p a b) = diagTorus p := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Gl2Lie.smul_eq_iff]
  exact mul_diagonal_comm_iff hab _

/-- `diag(1, 2) ∈ GL₂(ℚ_p)`, a regular element of the diagonal torus. -/
def diagOneTwo : GL (Fin 2) ℚ_[p] :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal ![1, 2]) (by simp)

theorem diagOneTwo_mem : diagOneTwo p ∈ diagTorus p := ⟨rfl, rfl⟩

/-- A conjugate `Z = g • diag(a, b)` whose centraliser is the diagonal torus is `diag(a, b)` or
`diag(b, a)`. -/
theorem eq_diag_of_stabilizer {a b : ℚ_[p]} (hab : a ≠ b) (g : GL (Fin 2) ℚ_[p])
    (hZ : MulAction.stabilizer _ (g • Gl2Lie.diag p a b) = diagTorus p) :
    g • Gl2Lie.diag p a b = Gl2Lie.diag p a b ∨ g • Gl2Lie.diag p a b = Gl2Lie.diag p b a := by
  set Z := g • Gl2Lie.diag p a b with hZdef
  have ht : diagOneTwo p • Z = Z := by
    rw [← MulAction.mem_stabilizer_iff, hZ]; exact diagOneTwo_mem p
  rw [Gl2Lie.smul_eq_iff] at ht
  obtain ⟨hZ01, hZ10⟩ := (mul_diagonal_comm_iff (K := ℚ_[p]) (a := 1) (b := 2)
    (by norm_num) Z.mat).1 ht.symm
  have hZd : Z.mat = diagonal ![Z.mat 0 0, Z.mat 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hZ01, hZ10]
  have hg := (Gl2Lie.smul_eq_iff p g _ Z).1 hZdef.symm
  rw [hZd, Gl2Lie.diag_mat] at hg
  have e : ∀ i j, (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j * ![a, b] j =
      ![Z.mat 0 0, Z.mat 1 1] i * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j := fun i j => by
    have := congrFun (congrFun hg i) j
    rwa [mul_diagonal, diagonal_mul] at this
  have hdet := GeneralLinearGroup.det_ne_zero g
  rw [det_fin_two] at hdet
  have c : ∀ {x y z : ℚ_[p]}, x ≠ 0 → x * y = z * x → z = y := fun hx h =>
    (mul_right_cancel₀ hx ((mul_comm _ _).trans h)).symm
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e00 e01 e10 e11
  by_cases h00 : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 = 0
  · have h01 : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 ≠ 0 := fun h => hdet (by simp [h00, h])
    have h10 : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 ≠ 0 := fun h => hdet (by simp [h00, h])
    right
    refine Gl2Lie.ext ?_
    rw [hZd, c h01 e01, c h10 e10]; rfl
  · by_cases h11 : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 = 0
    · have h01 : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 ≠ 0 := fun h => hdet (by simp [h11, h])
      exact absurd ((c h00 e00).symm.trans (c h01 e01)) hab
    · left
      refine Gl2Lie.ext ?_
      rw [hZd, c h00 e00, c h11 e11]; rfl

/-- On `GL₂(ℚ_p)`: with `𝒯 = {diagonal torus}`, `O_Y` at
a regular diagonal `Y = diag(a, b)` is the orbital integral over `T \ G` at `diag(a, b)` or at its
Weyl conjugate `diag(b, a)` (the conjugate in `T` is read off a choice). -/
theorem regularSemisimpleOrbitalIntegral_diag {a b : ℚ_[p]} (hab : a ≠ b)
    (μ : ∀ T : ({diagTorus p} : Set (Subgroup (GL (Fin 2) ℚ_[p]))),
      QuotientHaarData (GL (Fin 2) ℚ_[p]) (T : Subgroup (GL (Fin 2) ℚ_[p])))
    (f : Gl2Lie p → ℂ) :
    MulAction.regularSemisimpleOrbitalIntegral {diagTorus p} μ (Gl2Lie.diag p a b) f =
        (μ ⟨diagTorus p, rfl⟩).orbitalIntegral (Gl2Lie.diag p a b) f ∨
      MulAction.regularSemisimpleOrbitalIntegral {diagTorus p} μ (Gl2Lie.diag p a b) f =
        (μ ⟨diagTorus p, rfl⟩).orbitalIntegral (Gl2Lie.diag p b a) f := by
  have h : ∃ (T : ({diagTorus p} : Set (Subgroup (GL (Fin 2) ℚ_[p])))) (g : GL (Fin 2) ℚ_[p]),
      MulAction.stabilizer _ (g • Gl2Lie.diag p a b) = (T : Subgroup _) :=
    ⟨⟨diagTorus p, rfl⟩, 1, by rw [one_smul, stabilizer_diag p hab]⟩
  rw [MulAction.regularSemisimpleOrbitalIntegral, dif_pos h]
  have gen : ∀ (T : ({diagTorus p} : Set (Subgroup (GL (Fin 2) ℚ_[p])))) (g : GL (Fin 2) ℚ_[p]),
      MulAction.stabilizer (GL (Fin 2) ℚ_[p]) (g • Gl2Lie.diag p a b) =
        (T : Subgroup (GL (Fin 2) ℚ_[p])) →
      (μ T).orbitalIntegral (g • Gl2Lie.diag p a b) f =
          (μ ⟨diagTorus p, rfl⟩).orbitalIntegral (Gl2Lie.diag p a b) f ∨
        (μ T).orbitalIntegral (g • Gl2Lie.diag p a b) f =
          (μ ⟨diagTorus p, rfl⟩).orbitalIntegral (Gl2Lie.diag p b a) f := by
    rintro ⟨T, hT⟩ g hg
    obtain rfl : T = diagTorus p := hT
    rcases eq_diag_of_stabilizer p hab g hg with h' | h' <;> rw [h'] <;> simp
  exact gen _ _ h.choose_spec.choose_spec

/-- With `W_T`-invariance `O_{diag(b,a)} = O_{diag(a,b)}` (true for genuine Haar data; a separate
catalogue proposition), `O_Y` at `Y = diag(a, b)` is the orbital integral at `diag(a, b)`. -/
theorem regularSemisimpleOrbitalIntegral_diag_eq {a b : ℚ_[p]} (hab : a ≠ b)
    (μ : ∀ T : ({diagTorus p} : Set (Subgroup (GL (Fin 2) ℚ_[p]))),
      QuotientHaarData (GL (Fin 2) ℚ_[p]) (T : Subgroup (GL (Fin 2) ℚ_[p])))
    (f : Gl2Lie p → ℂ)
    (hW : (μ ⟨diagTorus p, rfl⟩).orbitalIntegral (Gl2Lie.diag p b a) f =
      (μ ⟨diagTorus p, rfl⟩).orbitalIntegral (Gl2Lie.diag p a b) f) :
    MulAction.regularSemisimpleOrbitalIntegral {diagTorus p} μ (Gl2Lie.diag p a b) f =
      (μ ⟨diagTorus p, rfl⟩).orbitalIntegral (Gl2Lie.diag p a b) f :=
  (regularSemisimpleOrbitalIntegral_diag p hab μ f).elim id (·.trans hW)

/-- Degenerate: with no tori in `𝒯`, `O_Y = 0` for every `Y`. -/
theorem regularSemisimpleOrbitalIntegral_empty {G V : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [MulAction G V]
    (μ : ∀ T : (∅ : Set (Subgroup G)), QuotientHaarData G (T : Subgroup G)) (Y : V)
    (f : V → ℂ) : MulAction.regularSemisimpleOrbitalIntegral ∅ μ Y f = 0 :=
  dif_neg fun ⟨T, _⟩ => T.2

end GL2

/-- On the abelian `ℝ` (`D ≡ 1`) the normalized orbital integral is the orbital integral. -/
theorem normalizedOrbitalIntegral_real (x : ℝ) (f : ℝ → ℂ) :
    (haarDataCount (MulAction.stabilizer P3 x)).normalizedOrbitalIntegral ℝ x f = f x := by
  rw [QuotientHaarData.normalizedOrbitalIntegral, orbitalIntegral_count,
    sum_quot_fixed _ (fun _ => rfl), weylDiscriminant_real]
  simp

/-- At `X = 2x` (`D(X) = -2`), fixed by `S₃`: `I_X(f) = |D(X)|^{1/2} f(X) = √2 f(X)`. -/
theorem normalizedOrbitalIntegral_aff (f : Aff → ℂ) :
    (haarDataCount (MulAction.stabilizer P3 (Aff.mk 2 0))).normalizedOrbitalIntegral ℝ
      (Aff.mk 2 0) f = (√2 : ℝ) * f (Aff.mk 2 0) := by
  rw [QuotientHaarData.normalizedOrbitalIntegral, orbitalIntegral_count,
    sum_quot_fixed _ (fun _ => rfl), weylDiscriminant_aff, norm_neg, Real.norm_ofNat]

/-- The 3-cycle `c = (0 1)(1 2)`. -/
abbrev c3 : P3 := Equiv.swap 0 1 * Equiv.swap 1 2

theorem sum_T2_indicator (g : P3) :
    ∑ h : T2, (if (h : P3) * g = c3 then (1 : ℂ) else 0) = if c3 * g⁻¹ ∈ T2 then 1 else 0 := by
  by_cases hm : c3 * g⁻¹ ∈ T2
  · rw [if_pos hm, Finset.sum_eq_single ⟨c3 * g⁻¹, hm⟩]
    · simp
    · intro h _ hne
      rw [if_neg]
      intro heq
      exact hne (Subtype.ext (eq_mul_inv_of_mul_eq heq))
    · simp
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun h _ => if_neg fun heq => hm ?_
    rw [← heq, mul_inv_cancel_right]
    exact h.2

/-- `α = 1_{c}` descends to the indicator of the coset `H c` in `H \ S₃`, `H = T2`:
`Σ_{h ∈ H} α(h g) = 1_{Hc}(Hg)`. (With `α(g h)` in place of `α(h g)` no `α` exists, as `Hc` is
not a union of left cosets.) -/
def cutoffC3 : DescentCutoff T2 count {Quotient.mk _ c3} where
  toFun g := if g = c3 then 1 else 0
  mem_smoothCompactSupport := ⟨IsLocallyConstant.of_discrete _,
    HasCompactSupport.of_compactSpace _⟩
  integral_eq_indicator g := by
    simp only [integral_count_fin]
    rw [sum_T2_indicator]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, mk_eq_mk_iff, Pi.one_apply]

/-- A cutoff descending to `1_{H c}` exists. -/
theorem nonempty_descentCutoff : Nonempty (DescentCutoff T2 count {Quotient.mk _ c3}) :=
  ⟨{ toFun := fun g => if g = c3 then 1 else 0
     mem_smoothCompactSupport := ⟨IsLocallyConstant.of_discrete _,
       HasCompactSupport.of_compactSpace _⟩
     integral_eq_indicator := fun g => by
       simp only [integral_count_fin]
       rw [sum_T2_indicator]
       simp only [Set.indicator_apply, Set.mem_singleton_iff, mk_eq_mk_iff, Pi.one_apply] }⟩

/-- `φ(Y) = ∫ f(g⁻¹ Y g) α(g) dg = f(c⁻¹ • Y)` for `α = 1_{c}`: conjugation by `g⁻¹`, not `g`
(`c ≠ c⁻¹`), and weighted by `α` (without it, `φ(Y) = Σ_g f(g⁻¹ • Y)`). -/
theorem descent_cutoffC3 (f : Fin 3 → ℂ) (Y : (Set.univ : Set (Fin 3))) :
    cutoffC3.descent count Set.univ f Y = f (c3⁻¹ • (Y : Fin 3)) := by
  simp only [DescentCutoff.descent, integral_count_fin, cutoffC3, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
