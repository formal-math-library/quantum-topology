import Canon.RepresentationTheory.GeometricLanglands.Oper.KostantGauge
import Canon.Algebra.Lie.SLTwoTriple.Kostant.Sanity
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.Tactic.FinCases

noncomputable section

open LieAlgebra LieAlgebra.SpecialLinear TensorProduct AlgebraicGeometry Topology
open scoped PowerSeries

namespace OperKostantGaugeSanity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Brackets vanish in a Lie subalgebra of the abelian `ℚ`. -/
theorem rat_subalgebra_lie (S : LieSubalgebra ℚ ℚ) (x y : S) : ⁅x, y⁆ = 0 :=
  Subtype.ext ((LieSubalgebra.coe_bracket S x y).trans
    ((Ring.lie_def _ _).trans (sub_eq_zero.2 (mul_comm _ _))))

/-- `ad y = 0` in a Lie subalgebra of `ℚ`. -/
theorem rat_subalgebra_ad (S : LieSubalgebra ℚ ℚ) (y : S) : ad ℚ S y = 0 :=
  LinearMap.ext fun z => rat_subalgebra_lie S y z

/-- `⁅⊤, ⊤⁆ = ⊥` in a Lie subalgebra of `ℚ`. -/
theorem rat_subalgebra_derived (S : LieSubalgebra ℚ ℚ) :
    ⁅(⊤ : LieIdeal ℚ S), (⊤ : LieIdeal ℚ S)⁆ = ⊥ :=
  (LieSubmodule.lie_eq_bot_iff _ _).2 fun x _ y _ => rat_subalgebra_lie S x y

/-- `⊤ ⊂ ℚ` is abelian. -/
instance : IsLieAbelian (⊤ : LieSubalgebra ℚ ℚ) := ⟨rat_subalgebra_lie ⊤⟩

/-- `2 × 2` rational matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ

/-- Conjugation `Ad g x = g x g⁻¹` of `GL₂(ℚ)` on `𝔤𝔩₂(ℚ)`. -/
def conj : Representation ℚ M2ˣ M2 where
  toFun g := LinearMap.mulLeft ℚ (g : M2) ∘ₗ LinearMap.mulRight ℚ ((g⁻¹ : M2ˣ) : M2)
  map_one' := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Units.val_one, inv_one, one_mul, mul_one, Module.End.one_apply]
  map_mul' g h := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Units.val_mul, mul_inv_rev, Module.End.mul_apply, mul_assoc]

/-- `Ad g x = g x g⁻¹`. -/
theorem conj_apply (g : M2ˣ) (x : M2) : conj g x = g * x * ((g⁻¹ : M2ˣ) : M2) := by
  simp only [conj, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, mul_assoc]

/-- Conjugation preserves the commutator. -/
theorem conj_lie (g : M2ˣ) (x y : M2) : conj g ⁅x, y⁆ = ⁅conj g x, conj g y⁆ := by
  simp only [conj_apply, Ring.lie_def, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]

/-- Upper-triangular matrices `𝔟 ⊂ 𝔤𝔩₂(ℚ)`. -/
def upper : LieSubalgebra ℚ M2 where
  carrier := {x | x 1 0 = 0}
  add_mem' ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all
  lie_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two] at *
    rw [hx, hy]; ring

/-- Diagonal matrices `𝔥 ⊂ 𝔤𝔩₂(ℚ)`. -/
def diagM2 : LieSubalgebra ℚ M2 where
  carrier := {x | x 0 1 = 0 ∧ x 1 0 = 0}
  add_mem' ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all
  lie_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two] at *
    rw [hx.1, hx.2, hy.1, hy.2]; constructor <;> ring

/-- The upper-triangular `𝔟 ⊂ 𝔤𝔩₂(ℚ)` is solvable: `[𝔟, 𝔟]` has zero diagonal, so
`[[𝔟, 𝔟], [𝔟, 𝔟]] = 0`. -/
theorem upper_isSolvable : IsSolvable upper := by
  have ind : ∀ (I J : LieIdeal ℚ upper) (P : upper → Prop), P 0 → (∀ a b, P a → P b → P (a + b))
      → (∀ (c : ℚ) a, P a → P (c • a)) → (∀ x ∈ I, ∀ y ∈ J, P ⁅x, y⁆) → ∀ z ∈ ⁅I, J⁆, P z := by
    intro I J P h0 hadd hsmul hlie z hz
    have hz' : z ∈ (⁅I, J⁆ : LieSubmodule ℚ upper upper).toSubmodule := hz
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz'
    clear hz
    induction hz' using Submodule.span_induction with
    | mem a ha => obtain ⟨x, hx, y, hy, rfl⟩ := ha; exact hlie x hx y hy
    | zero => exact h0
    | add a b _ _ ha hb => exact hadd a b ha hb
    | smul c a _ ha => exact hsmul c a ha
  have one : ∀ z ∈ derivedSeries ℚ upper 1, (z : M2) 0 0 = 0 ∧ (z : M2) 1 1 = 0 := by
    intro z hz
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] at hz
    refine ind ⊤ ⊤ (fun z : upper => (z : M2) 0 0 = 0 ∧ (z : M2) 1 1 = 0)
      ⟨rfl, rfl⟩ (fun a b ha hb => ?_) (fun c a ha => ?_) (fun x _ y _ => ?_) z hz
    · change (a : M2) 0 0 + (b : M2) 0 0 = 0 ∧ (a : M2) 1 1 + (b : M2) 1 1 = 0
      rw [ha.1, hb.1, ha.2, hb.2]; simp
    · change c * (a : M2) 0 0 = 0 ∧ c * (a : M2) 1 1 = 0
      rw [ha.1, ha.2]; simp
    · obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      change x 1 0 = 0 at hx
      change y 1 0 = 0 at hy
      change (x * y - y * x) 0 0 = 0 ∧ (x * y - y * x) 1 1 = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
      constructor <;> ring
  have two : derivedSeries ℚ upper 2 = ⊥ := by
    refine eq_bot_iff.2 fun z hz => ?_
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def] at hz
    rw [LieSubmodule.mem_bot]
    refine ind _ _ (fun z : upper => z = 0) rfl (fun a b ha hb => by rw [ha, hb, add_zero])
      (fun c a ha => by rw [ha, smul_zero]) (fun x hx y hy => ?_) z hz
    have hx' := one x hx
    have hy' := one y hy
    obtain ⟨x, hx10⟩ := x
    obtain ⟨y, hy10⟩ := y
    change x 1 0 = 0 at hx10
    change y 1 0 = 0 at hy10
    simp only at hx' hy'
    apply Subtype.ext
    change x * y - y * x = 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hx10, hy10, hx', hy']
  exact IsSolvable.mk two

/-- The trivial torus preserves `𝔟`. -/
theorem bot_preserves : ∀ t ∈ (⊥ : Subgroup M2ˣ), ∀ x, conj t x ∈ upper ↔ x ∈ upper := by
  intro t ht x; rw [Subgroup.mem_bot.1 ht, map_one, Module.End.one_apply]

/-- Every `g` normalises the trivial torus. -/
theorem mem_normalizer_bot (g : M2ˣ) : g ∈ Subgroup.normalizer ((⊥ : Subgroup M2ˣ) : Set M2ˣ) :=
  Subgroup.mem_normalizer_iff.2 fun h => by simp

/-- The swap `s = (0, 1; 1, 0)`. -/
def sU : M2ˣ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two],
  by simp [Matrix.one_fin_two]⟩

/-- The lower unipotent `v = (1, 0; 1, 1)`, `v⁻¹ = (1, 0; -1, 1)`. -/
def vU : M2ˣ := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by simp [Matrix.one_fin_two],
  by simp [Matrix.one_fin_two]⟩

/-- `𝔰𝔩₂(ℚ)`. -/
abbrev sl2 := sl (Fin 2) ℚ

/-- `h = diag(1, -1)`. -/
abbrev hh : sl2 := singleSubSingle 0 1 1

/-- `e = E₁₂`. -/
abbrev ee : sl2 := single 0 1 zero_ne_one 1

/-- `f = E₂₁`. -/
abbrev ff : sl2 := single 1 0 one_ne_zero 1

/-- `⁅h, e⁆ = 2e`. -/
theorem lie_hh_ee : ⁅hh, ee⁆ = (2 : ℚ) • ee := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  norm_num

/-- `⁅e, f⁆ = h`. -/
theorem lie_ee_ff : ⁅ee, ff⁆ = hh := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def]

/-- The polynomial ring `ℚ[X₀, X₁, …]` and its derivations. -/
abbrev DerMv := Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ)

/-- All derivations of `ℚ[X₀, X₁, …]`. -/
abbrev topDer : LieSubalgebra ℚ DerMv := ⊤

/-- The `PGL₂`-oper `∂ₜ + t⁻¹(f + χ e)` has residue `χ`. -/
theorem canonical_mem_residueFiber (χ : ℚ) :
    PoleOrderOpers.mk (PoleOperForm.canonical 1 (PowerSeries.C χ)) ∈
      PoleOrderOpers.residueFiber (k := ℚ) χ := by
  show PoleOperForm.residue _ = χ
  simp [PoleOperForm.residue, PoleOperForm.canonical, slTwoCasimir, Matrix.det_fin_two]

/-- The torus model `𝔥 = 𝔟 = 𝔤 = ℚ`. -/
def torusPair : BorelCartanPair ℚ ℚ where
  borel := ⊤
  cartan := ⊤
  cartan_le := le_rfl
  isCartanSubalgebra := ⟨inferInstance, top_le_iff.1 (LieSubalgebra.le_normalizer _)⟩
  isSolvable := inferInstance
  maximal _ hb _ := top_le_iff.1 hb

/-- For a torus `𝔫 = [𝔟, 𝔟] = 0`. -/
theorem torusPair_nilradical : torusPair.nilradical = ⊥ := rat_subalgebra_derived _

/-- Non-instance of the zero map: `𝔥 → 𝔟/𝔫` does not kill `1` (it is injective). -/
theorem torusPair_cartanToQuotient_ne_zero :
    torusPair.cartanToQuotient ⟨1, LieSubalgebra.mem_top 1⟩ ≠ 0 := by
  intro h
  have h2 : LieSubmodule.Quotient.mk' torusPair.nilradical
      (⟨1, LieSubalgebra.mem_top 1⟩ : torusPair.borel) = 0 := h
  have h3 := (LieSubmodule.Quotient.mk_eq_zero _).1 h2
  rw [torusPair_nilradical, LieSubmodule.mem_bot] at h3
  exact one_ne_zero (congrArg Subtype.val h3)

/-- Non-instance, on `𝔤𝔩₂(ℚ)`: `(𝔥, 𝔥)` with `𝔥` the diagonal is not a Borel–Cartan pair. `𝔥` is
solvable (abelian) but not maximal: `𝔥 ⊊ 𝔟` upper triangular, which is solvable. -/
theorem not_exists_borelCartanPair_diagonal :
    ¬ ∃ P : BorelCartanPair ℚ M2, P.borel = diagM2 ∧ P.cartan = diagM2 := by
  rintro ⟨P, hb, -⟩
  have h := P.maximal upper (by rw [hb]; exact fun x hx => hx.2) upper_isSolvable
  have he : (!![0, 1; 0, 0] : M2) ∈ P.borel := by
    rw [← h]; show (!![0, 1; 0, 0] : M2) 1 0 = 0; simp
  rw [hb] at he
  exact absurd he.1 (by simp)

/-- Agreement: `y ∈ 𝔟^{[ẇ]}` iff `Ad_ẇ⁻¹ y ∈ 𝔟`, i.e. `𝔟^w = Ad_ẇ(𝔟)` for any lift `ẇ`. -/
theorem mem_weylConjugate_mk {K L G : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [Group G]
    (Ad : Representation K G L) (hAd : ∀ g (x y : L), Ad g ⁅x, y⁆ = ⁅Ad g x, Ad g y⁆)
    (T : Subgroup G) (b : LieSubalgebra K L) (hT : ∀ t ∈ T, ∀ x, Ad t x ∈ b ↔ x ∈ b)
    (n : Subgroup.normalizer (T : Set G)) (y : L) :
    y ∈ LieSubalgebra.weylConjugate Ad hAd T b hT (QuotientGroup.mk n) ↔ Ad (n : G)⁻¹ y ∈ b :=
  Iff.rfl

/-- `𝔟^s` for the swap `s` contains `E₂₁` (`𝔟^s = 𝔟^-`). -/
theorem lower_mem_weylConjugate_s : !![0, 0; 1, 0] ∈ LieSubalgebra.weylConjugate conj conj_lie ⊥
    upper bot_preserves (QuotientGroup.mk ⟨sU, mem_normalizer_bot sU⟩) := by
  show (conj sU⁻¹ !![0, 0; 1, 0]) 1 0 = 0
  simp [conj_apply, sU]

/-- Non-instance: `E₁₂ ∉ 𝔟^s` (`𝔟^s ≠ 𝔟`). -/
theorem upper_not_mem_weylConjugate_s : !![0, 1; 0, 0] ∉ LieSubalgebra.weylConjugate conj conj_lie ⊥
    upper bot_preserves (QuotientGroup.mk ⟨sU, mem_normalizer_bot sU⟩) := by
  intro h
  change (conj sU⁻¹ !![0, 1; 0, 0]) 1 0 = 0 at h
  simp [conj_apply, sU] at h

/-- Test, direction of `Ad`: `(-1, 1; -1, 1) = Ad_v E₁₂ ∈ 𝔟^v` (not in `Ad_v⁻¹ 𝔟`). -/
theorem mem_weylConjugate_v : !![-1, 1; -1, 1] ∈ LieSubalgebra.weylConjugate conj conj_lie ⊥
    upper bot_preserves (QuotientGroup.mk ⟨vU, mem_normalizer_bot vU⟩) := by
  show (conj vU⁻¹ !![-1, 1; -1, 1]) 1 0 = 0
  simp [conj_apply, vU]

/-- The functional `x = e₀* + 3 e₁*` on `ℚ²`. -/
def xDual : Module.Dual ℚ (Fin 2 → ℚ) := LinearMap.proj 0 + (3 : ℚ) • LinearMap.proj 1

/-- `d(X₀X₁)(x) = x(e₁) e₀ + x(e₀) e₁ = (3, 1)`. -/
theorem dualGradient_mul : (Pi.basisFun ℚ (Fin 2)).dualGradient
    (MvPolynomial.X 0 * MvPolynomial.X 1) xDual = ![3, 1] := by
  ext i
  fin_cases i <;>
    simp [Module.Basis.dualGradient, Derivation.leibniz, MvPolynomial.pderiv_X,
      xDual, Pi.single_apply]

/-- Characterisation: the differential of a coordinate function `X_i` is `b_i`, at every `x`. -/
theorem dualGradient_X {K M ι : Type*} [CommRing K] [AddCommGroup M] [Module K M] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K M) (i : ι) (x : Module.Dual K M) :
    b.dualGradient (MvPolynomial.X i) x = b i := by
  simp [Module.Basis.dualGradient, MvPolynomial.pderiv_X, Pi.single_apply]

/-- In the abelian `ℚ`, `t^∨ = 1` is its own distinguished element (`n_t = 0`). -/
theorem isDistinguishedElement_one_one : IsDistinguishedElement ℚ (1 : ℚ) 1 := by
  refine ⟨show (1 : ℚ) - 1 ∈ centralizer ℚ {(1 : ℚ)} from fun x _ => by simp,
    ⟨1, by rw [pow_one, rat_subalgebra_ad]⟩, ?_,
    fun y => by rw [rat_subalgebra_ad, rat_subalgebra_ad]⟩
  have e : ∀ h', (⟨(1 : ℚ) - 1, h'⟩ : centralizer ℚ {(1 : ℚ)}) = 0 :=
    fun _ => Subtype.ext (sub_self _)
  rw [e]
  exact zero_mem _

/-- Non-instance: in the abelian `ℚ`, `2` is not distinguished for `1` (`1 ∉ [𝔤, 𝔤] = 0`). -/
theorem not_isDistinguishedElement_one_two : ¬ IsDistinguishedElement ℚ (1 : ℚ) 2 := by
  rintro ⟨h, -, hmem, -⟩
  rw [rat_subalgebra_derived, LieSubmodule.mem_bot] at hmem
  have := congrArg Subtype.val hmem
  norm_num at this

/-- Characterisation: every stabiliser `{D | D p = 0}` is open. -/
theorem isOpen_stabilizer {k P : Type*} [CommRing k] [CommRing P] [Algebra k P]
    (A : LieSubalgebra k (Derivation k P P)) (p : P) :
    IsOpen[Derivation.canonicalTopology A] {D : A | (D : Derivation k P P) p = 0} := by
  let _ : TopologicalSpace A := Derivation.canonicalTopology A
  let _ : TopologicalSpace P := ⊥
  have _ : DiscreteTopology P := ⟨rfl⟩
  exact (continuous_iInf_dom (i := p) continuous_induced_dom).isOpen_preimage {(0 : P)}
    (isOpen_discrete _)

/-- On `Der ℚ[X]` (a derivation is fixed by `D X`) the topology is discrete. -/
theorem isOpen_zero_polynomial :
    IsOpen[Derivation.canonicalTopology (⊤ : LieSubalgebra ℚ
      (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)))] {0} := by
  convert isOpen_stabilizer (⊤ : LieSubalgebra ℚ (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)))
    Polynomial.X using 1
  ext D
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl; exact Derivation.zero_apply _
  · exact fun h => Subtype.ext (Polynomial.derivation_ext (h.trans (Derivation.zero_apply _).symm))

/-- Non-instance of the discrete topology: on `Der ℚ[X₀, X₁, …]`, `{0}` is not open (finitely
many stabilisers always contain some `∂/∂X_n ≠ 0`). -/
theorem not_isOpen_zero_mvPolynomial : ¬ IsOpen[Derivation.canonicalTopology topDer] {0} := by
  intro hU
  have h0 : ({0} : Set topDer) ∈ @nhds topDer (⨅ p : MvPolynomial ℕ ℚ,
      TopologicalSpace.induced (fun D : topDer => (D : DerMv) p) ⊥) 0 :=
    @IsOpen.mem_nhds topDer (Derivation.canonicalTopology topDer) _ _ hU (Set.mem_singleton _)
  rw [nhds_iInf] at h0
  obtain ⟨I, hI, V, hV, hEq⟩ := Filter.mem_iInf.1 h0
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (hI.toFinset.biUnion fun p => p.vars)
  let D : topDer := ⟨MvPolynomial.pderiv n, LieSubalgebra.mem_top _⟩
  have hD : D ∈ ⋂ i, V i := by
    refine Set.mem_iInter.2 fun i => ?_
    have hi := hV i
    rw [nhds_induced (T := ⊥)] at hi
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 hi
    apply hsub
    change (MvPolynomial.pderiv n : DerMv) i.1 ∈ t
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars
      fun h => hn (Finset.mem_biUnion.2 ⟨i.1, hI.mem_toFinset.2 i.2, h⟩)]
    exact @mem_of_mem_nhds _ ⊥ _ _ ht
  rw [← hEq] at hD
  have := congrArg (fun E : topDer => (E : DerMv) (MvPolynomial.X n)) hD
  simp [D] at this

/-- Test (69): for the principal triple `i = id` on `𝔰𝔩₂`, `M₀ = -ρ̌ = -½ h`. -/
theorem kostantGaugeTerm_zero :
    kostantGaugeTerm KostantSanity.idTriple (Fin.elim0 : Fin 0 → sl2)
      (Fin.elim0 : Fin 0 → ℚ) 0 (by norm_num) = -((1 : ℚ) ⊗ₜ ((2 : ℚ)⁻¹ • hh)) := by
  simp only [kostantGaugeTerm, show (0 : ℤ) ≠ -1 by norm_num, if_false, if_true]
  rfl

/-- Characterisation (Lie compatibility with `[L₀, L₁] = -L₁`): `⁅M₀, M₁⁆ = -M₁`. -/
theorem lie_kostantGaugeTerm_zero_one {L A ι : Type*} [LieRing L] [LieAlgebra ℚ L] [CommRing A]
    [Algebra ℚ A] [Fintype ι] (i : PrincipalSl2Triple ℚ L) (e : ι → L) (u : ι → A) :
    ⁅kostantGaugeTerm i e u 0 (by norm_num), kostantGaugeTerm i e u 1 (by norm_num)⁆ =
      -kostantGaugeTerm i e u 1 (by norm_num) := by
  simp only [kostantGaugeTerm, show (0 : ℤ) ≠ -1 by norm_num, show (1 : ℤ) ≠ -1 by norm_num,
    show (1 : ℤ) ≠ 0 by norm_num, if_false, if_true]
  rw [neg_lie, lie_neg, neg_neg, neg_neg, ExtendScalars.bracket_tmul, mul_one, smul_lie,
    ← LieHom.map_lie, lie_hh_ee, map_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Characterisation (`[L₁, L₋₁] = 2L₀`, `u = 0`): `⁅M₁, M₋₁⁆ = 2 M₀`. -/
theorem lie_kostantGaugeTerm_one_negOne {L A ι : Type*} [LieRing L] [LieAlgebra ℚ L] [CommRing A]
    [Algebra ℚ A] [Fintype ι] (i : PrincipalSl2Triple ℚ L) (e : ι → L) :
    ⁅kostantGaugeTerm i e (0 : ι → A) 1 (by norm_num),
      kostantGaugeTerm i e (0 : ι → A) (-1) le_rfl⁆ =
      (2 : ℚ) • kostantGaugeTerm i e (0 : ι → A) 0 (by norm_num) := by
  simp only [kostantGaugeTerm, show (0 : ℤ) ≠ -1 by norm_num, show (1 : ℤ) ≠ -1 by norm_num,
    show (1 : ℤ) ≠ 0 by norm_num, if_false, if_true, Pi.zero_apply, zero_tmul,
    Finset.sum_const_zero, add_zero]
  rw [neg_lie, ExtendScalars.bracket_tmul, mul_one, ← LieHom.map_lie, lie_ee_ff, smul_neg,
    ← TensorProduct.tmul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]

/-- `Op^RS` of `PGL₂` over `ℚ`. -/
abbrev OpRS := PoleOrderOpers ℚ 1

/-- `Res - χ` vanishes on `Op^{RS,χ}`, so lies in its ideal. -/
theorem residue_sub_mem (χ : ℚ) :
    (fun x : OpRS => x.residue - χ) ∈
      PoleOrderOpers.residueFiberIdeal (RingHom.id (OpRS → ℚ)) χ :=
  fun _ hx => sub_eq_zero.2 hx

/-- Non-instance: `Op^{RS,χ} ≠ ∅` (it contains `∂ₜ + t⁻¹(f + χ e)`), so `1 ∉ I`, `Z^{RS,χ} ≠ 0`. -/
theorem one_not_mem_residueFiberIdeal (χ : ℚ) :
    (1 : OpRS → ℚ) ∉ PoleOrderOpers.residueFiberIdeal (RingHom.id (OpRS → ℚ)) χ := by
  intro h
  have hx : PoleOrderOpers.mk (PoleOperForm.canonical 1 (PowerSeries.C χ)) ∈
      PoleOrderOpers.residueFiber (k := ℚ) χ := by
    show PoleOperForm.residue _ = χ
    simp [PoleOperForm.residue, PoleOperForm.canonical, slTwoCasimir, Matrix.det_fin_two]
  exact one_ne_zero (h _ hx)

/-- `Fun(Op^RS)` acting on every `ℚ`-module through evaluation at the oper of residue `χ₀`. -/
def evalCenter (χ₀ : ℚ) : (OpRS → ℚ) →+* CategoryTheory.CatCenter (ModuleCat.{0} ℚ) :=
  (CategoryTheory.Linear.toCatCenter ℚ (ModuleCat.{0} ℚ)).comp
    (Pi.evalRingHom (fun _ : OpRS => ℚ)
      (PoleOrderOpers.mk (PoleOperForm.canonical 1 (PowerSeries.C χ₀))))

/-- `ℚ`, with the centre acting through the oper of residue `χ`, lies in
`ĝ_crit-mod^{RS,χ}`: every function vanishing on `Op^{RS,χ}` acts by `0`. -/
theorem isOverClosed_residueFiberIdeal (χ : ℚ) :
    CategoryTheory.CatCenter.IsOverClosed (evalCenter χ)
      (PoleOrderOpers.residueFiberIdeal (RingHom.id (OpRS → ℚ)) χ) (ModuleCat.of ℚ ℚ) := by
  intro z hz
  simp only [evalCenter, RingHom.comp_apply, Pi.evalRingHom_apply,
    CategoryTheory.Linear.toCatCenter_apply_app]
  rw [show z _ = 0 from hz _ (canonical_mem_residueFiber χ), zero_smul]

/-- Non-instance: with the centre acting through the oper of residue `0`, `ℚ` is not in
`ĝ_crit-mod^{RS,1}`: `Res - 1 ∈ I` acts by `-1 ≠ 0`. -/
theorem not_isOverClosed_residueFiberIdeal :
    ¬ CategoryTheory.CatCenter.IsOverClosed (evalCenter 0)
      (PoleOrderOpers.residueFiberIdeal (RingHom.id (OpRS → ℚ)) 1) (ModuleCat.of ℚ ℚ) := by
  intro h
  have h1 := congrArg (fun f => f.hom (1 : ℚ)) (h _ (residue_sub_mem 1))
  have hr : (PoleOrderOpers.mk (PoleOperForm.canonical 1 (PowerSeries.C (0 : ℚ)))).residue = 0 :=
    canonical_mem_residueFiber 0
  rw [map_zero] at hr
  simp [evalCenter] at h1
  rw [hr] at h1
  norm_num at h1

end OperKostantGaugeSanity
