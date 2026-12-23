import Canon.Lemmas.Cluster.DiagonalizablePoints
import Canon.Skein.Cluster.Ensemble.Lattice
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

noncomputable section

open CategoryTheory AlgebraicGeometry Module

namespace ClusterAlgebra.FeedLattice.Sanity

/-- The feed of type `A₂`. -/
def a2 : Feed (Fin 2) := ⟨!![0, 1; -1, 0], ![1, 1], by decide, by decide⟩

/-- The feed of type `B₂` with `d = (1, 2)`. -/
def b2 : Feed (Fin 2) := ⟨!![0, 2; -1, 0], ![1, 2], by decide, by decide⟩

/-- The feed of type `B₂` with `d = (2, 1)`. -/
def c2 : Feed (Fin 2) := ⟨!![0, 1; -2, 0], ![2, 1], by decide, by decide⟩

theorem a2_ε : a2.ε = !![0, 1; -1, 0] := rfl
theorem b2_ε : b2.ε = !![0, 2; -1, 0] := rfl
theorem c2_ε : c2.ε = !![0, 1; -2, 0] := rfl
theorem b2L_basis : b2.toFeedLattice.basis = Pi.basisFun ℤ (Fin 2) := rfl
theorem b2L_d : b2.toFeedLattice.d = ![1, 2] := rfl
theorem c2L_d : c2.toFeedLattice.d = ![2, 1] := rfl

/-- The lattice form (FG (26)) of the `B₂` feed: `Λ_X = ℤ²` with its standard basis, multipliers
`d = (1, 2)` and the skew form `(e_0, e_1)_X = 1 = −(e_1, e_0)_X` (`ε̂`, with `ε_01 = 2`). -/
def b2Lattice : FeedLattice (Fin 2) (Fin 2 → ℤ) := b2.toFeedLattice

/-- The form of `b2` is `(v, w) ↦ v₀ w₁ − v₁ w₀`. -/
theorem b2L_form (v w : Fin 2 → ℤ) :
    b2.toFeedLattice.form v w = (v 0 : ℚ) * w 1 - v 1 * w 0 := by
  simp [Feed.toFeedLattice, b2, Fin.sum_univ_two]
  ring

/-- The quasidual basis vectors are the `f_i`. -/
theorem quasidualBasis_coe {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (i : I) : (L.quasidualBasis i : Λ →ₗ[ℤ] ℚ) = L.quasidual i := by
  exact congrArg Subtype.val (Basis.span_apply _ i)

/-- `f_i(e_j) = δ_ij / d_i`. -/
theorem quasidual_basis {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (i j : I) :
    L.quasidual i (L.basis j) = if j = i then (L.d i : ℚ)⁻¹ else 0 := by
  simp only [quasidual, LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- `f_i(e_j)` for `b2`. -/
theorem b2L_quasidual (i j : Fin 2) :
    b2.toFeedLattice.quasidual i (Pi.single j 1) =
      if j = i then ((![1, 2] i : ℤ) : ℚ)⁻¹ else 0 := by
  have h := quasidual_basis b2.toFeedLattice i j
  rw [b2L_basis, Pi.basisFun_apply, b2L_d] at h
  exact h

/-- `p*(x) = (x, ∗)_X`. -/
theorem pStar_coe {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (x : Λ) : (L.pStar x : Λ →ₗ[ℤ] ℚ) = L.form x := rfl

/-- `inl i ↦ e_i` in the basis of `Λ_D`. -/
theorem doubleBasis_inl {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (i : I) : L.doubleBasis (.inl i) = (L.basis i, 0) := by
  simp [doubleBasis, Basis.prod_apply]

/-- `inr i ↦ f_i` in the basis of `Λ_D`. -/
theorem doubleBasis_inr {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (i : I) : L.doubleBasis (.inr i) = (0, L.quasidualBasis i) := by
  simp [doubleBasis, Basis.prod_apply]

/-- Coordinates of basis vectors. -/
theorem coord_basis {ι M : Type} [DecidableEq ι] [AddCommGroup M] (b : Basis ι ℤ M) (i j : ι) :
    b.coord i (b j) = if j = i then 1 else 0 := by
  simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

/-- The pairing `⟨φ ∧ ψ, c • x ∧ y⟩ = c (φ(x) ψ(y) − ψ(x) φ(y))`. -/
theorem pair_smul_ιMulti {M : Type} [AddCommGroup M] (φ ψ : Module.Dual ℤ M) (c : ℤ) (x y : M) :
    exteriorPower.pairingDual ℤ M 2 (exteriorPower.ιMulti ℤ 2 ![φ, ψ])
      (c • exteriorPower.ιMulti ℤ 2 ![x, y]) = c * (φ x * ψ y - ψ x * φ y) := by
  rw [map_smul, exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
  rfl

/-- Characterisation: the feed read off the lattice form of a feed `i` is `i`
(`d_b · (e_a, e_b)_X = d_b · ε_ab / d_b = ε_ab`). -/
theorem toFeed_toFeedLattice {I : Type} [Fintype I] [DecidableEq I] (i : Feed I) :
    i.toFeedLattice.toFeed = i := by
  refine Feed.ext (Matrix.ext fun a b => ?_) rfl
  have hb : (i.d b : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos b).ne'
  have h : (i.d b : ℚ) * i.toFeedLattice.form (Pi.basisFun ℤ I a) (Pi.basisFun ℤ I b) =
      i.ε a b := by
    simp [Feed.toFeedLattice, Pi.basisFun_apply, Pi.single_apply]; field_simp
  show ⌊(i.d b : ℚ) * i.toFeedLattice.form (Pi.basisFun ℤ I a) (Pi.basisFun ℤ I b)⌋ = i.ε a b
  rw [h, Int.floor_intCast]

/-- Agreement: in the lattice form of `b2`, `(e_0, e_1)_X = ε_01 / d_1 = 1` and
`(e_1, e_0)_X = ε_10 / d_0 = −1`: the form is `ε̂`, not `ε`. -/
theorem form_b2 :
    b2.toFeedLattice.form (Pi.single 0 1) (Pi.single 1 1) = 1 ∧
      b2.toFeedLattice.form (Pi.single 1 1) (Pi.single 0 1) = -1 := by
  simp [Feed.toFeedLattice, b2, Fin.sum_univ_two]

/-- Non-instance: a form with `d = 1` and `(e_0, e_1)_X = 1/2` is not the lattice form of a feed
(`ε_01 = 1/2 ∉ ℤ`). -/
theorem not_feedLattice_half :
    ¬∃ L : FeedLattice (Fin 2) (Fin 2 → ℤ), L.d = 1 ∧ L.form (L.basis 0) (L.basis 1) = 1 / 2 := by
  rintro ⟨L, hd, hf⟩
  obtain ⟨n, hn⟩ := L.integral 0 1
  rw [hd, hf] at hn
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [← hn]; norm_num
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- Characterisation: the opposite lattice has exchange matrix `−ε`. -/
theorem op_toFeed_ε {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) : L.op.toFeed.ε = -L.toFeed.ε := by
  ext a b
  obtain ⟨n, hn⟩ := L.integral a b
  show ⌊(L.d b : ℚ) * -L.form (L.basis a) (L.basis b)⌋ =
    -⌊(L.d b : ℚ) * L.form (L.basis a) (L.basis b)⌋
  rw [mul_neg, hn, Int.floor_intCast, ← Int.cast_neg, Int.floor_intCast]

/-- For `a2`, `X = (5, 7)`, `B = (2, 3)`: `X̃_0 = X_0 B_1 = 15`,
`X̃_1 = X_1 B_0⁻¹ = 7/2`. -/
theorem tildeX_a2 :
    a2.tildeX (K := ℚ) ![5, 7] ![2, 3] 0 = 15 ∧ a2.tildeX (K := ℚ) ![5, 7] ![2, 3] 1 = 7 / 2 := by
  simp [Feed.tildeX, a2, Fin.prod_univ_two]; norm_num

/-- Degenerate: for `ε = 0`, `X̃ = X`. -/
theorem tildeX_of_ε_eq_zero {I K : Type} [Fintype I] [Field K] (i : Feed I) (h : i.ε = 0)
    (X B : I → K) : i.tildeX X B = X := by
  funext a; simp [Feed.tildeX, h]

/-- For `b2` (`d_1 = 2`), `f_1(e_1) = 1/2` and `f_1(e_0) = 0`. -/
theorem quasidual_b2 :
    (b2.toFeedLattice.quasidualBasis 1 : (Fin 2 → ℤ) →ₗ[ℤ] ℚ) (Pi.single 1 1) = 1 / 2 ∧
      (b2.toFeedLattice.quasidualBasis 1 : (Fin 2 → ℤ) →ₗ[ℤ] ℚ) (Pi.single 0 1) = 0 := by
  rw [quasidualBasis_coe, b2L_quasidual, b2L_quasidual]
  norm_num

/-- Non-instance: `f_1` of `b2` is not `ℤ`-valued, so `Λ*_X ⊋ Hom(Λ_X, ℤ)`. -/
theorem quasidual_b2_not_integral : ¬∃ g : (Fin 2 → ℤ) →ₗ[ℤ] ℤ,
    Algebra.linearMap ℤ ℚ ∘ₗ g = (b2.toFeedLattice.quasidualBasis 1 : (Fin 2 → ℤ) →ₗ[ℤ] ℚ) := by
  rintro ⟨g, hg⟩
  have h := congrArg (fun φ : (Fin 2 → ℤ) →ₗ[ℤ] ℚ => φ (Pi.single 1 1)) hg
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply, quasidual_b2.1] at h
  have h' : (g (Pi.single 1 1) : ℚ) = 1 / 2 := by simpa using h
  have h2 : ((2 * g (Pi.single 1 1) : ℤ) : ℚ) = 1 := by push_cast; rw [h']; norm_num
  have : 2 * g (Pi.single 1 1) = 1 := by exact_mod_cast h2
  omega

/-- For `b2`, `p*(e_0) = ε_01 f_1 = 2 f_1` and `p*(e_1) = ε_10 f_0 = −f_0`. -/
theorem pStar_b2 :
    b2.toFeedLattice.pStar (Pi.single 0 1) = 2 • b2.toFeedLattice.quasidualBasis 1 ∧
      b2.toFeedLattice.pStar (Pi.single 1 1) = -b2.toFeedLattice.quasidualBasis 0 := by
  constructor <;> refine Subtype.ext ((Pi.basisFun ℤ (Fin 2)).ext fun k => ?_) <;>
    fin_cases k <;>
    norm_num [pStar_coe, quasidualBasis_coe, b2L_form, b2L_quasidual, Pi.basisFun_apply]

/-- Characterisation: `i*` is an involution. -/
theorem iStar_iStar {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (x : L.DoubleLattice) : L.iStar (L.iStar x) = x :=
  Prod.ext rfl (by simp [iStar])

/-- Characterisation (FG (31), left square): `j* ∘ π* = (id, id)`, `(l, r) ↦ l + r`. -/
theorem jStar_piStar {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (l r : Λ) : L.jStar (L.piStar (l, r)) = l + r := by
  simp [jStar, piStar]

/-- Characterisation: `ϕ*(f) = f^o − f`, i.e. `(0, φ) ↦ (−φ, φ)`. -/
theorem phiStar_dual {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (φ : L.dualLattice) : L.phiStar (0, φ) = (-φ, φ) := by
  simp [phiStar]

/-- Test (FG (27)(ii)): for `b2`, `π*(0 ⊕ e_0) = e_0 + p*(e_0) = (e_0, ε_01 f_1) = (e_0, 2 f_1)`:
the `p*` block of `π*` acts on the right summand. -/
theorem piStar_b2 : b2.toFeedLattice.piStar (0, Pi.single 0 1) =
    (Pi.single 0 1, 2 • b2.toFeedLattice.quasidualBasis 1) := by
  simp [piStar, ← pStar_b2.1]

/-- Test (FG (27)(iii)): for `b2`, `ϕ*(e_0) = p*(e_0) = 2 f_1`, in the first summand. -/
theorem phiStar_b2 : b2.toFeedLattice.phiStar (Pi.single 0 1, 0) =
    (2 • b2.toFeedLattice.quasidualBasis 1, 0) := by
  simp [phiStar, ← pStar_b2.1]

/-- The `f_0 ∧ f_1` coefficient of `ω*_X` for `c2` is `ε̃_01 = d_0 ε_01 = 2`. -/
theorem omegaStarX_c2 :
    exteriorPower.pairingDual ℤ _ 2 (exteriorPower.ιMulti ℤ 2
      ![c2.toFeedLattice.quasidualBasis.coord 0, c2.toFeedLattice.quasidualBasis.coord 1])
      c2.toFeedLattice.omegaStarX = 2 := by
  simp only [omegaStarX, map_add, pair_smul_ιMulti, coord_basis, Fin.sum_univ_two,
    toFeed_toFeedLattice, c2L_d, c2_ε]
  norm_num [max_def]

/-- Degenerate: `ω*_X = 0` when `ε = 0`. -/
theorem omegaStarX_of_ε_eq_zero {I : Type} [Fintype I] [DecidableEq I] (i : Feed I)
    (h : i.ε = 0) : i.toFeedLattice.omegaStarX = 0 := by
  simp [omegaStarX, toFeed_toFeedLattice, h]

/-- `ω^o_X` lives on the second summand: its `f^o_0 ∧ f^o_1` coefficient for `c2` is 2. -/
theorem omegaO_c2 :
    exteriorPower.pairingDual ℤ _ 2 (exteriorPower.ιMulti ℤ 2
      ![c2.toFeedLattice.quasidualBasis.coord 0 ∘ₗ LinearMap.snd ℤ _ _,
        c2.toFeedLattice.quasidualBasis.coord 1 ∘ₗ LinearMap.snd ℤ _ _])
      c2.toFeedLattice.omegaO = 2 := by
  simp only [omegaO, map_add, pair_smul_ιMulti, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.inr_apply, coord_basis, Fin.sum_univ_two, toFeed_toFeedLattice, c2L_d, c2_ε]
  norm_num [max_def]

/-- The `f_1 ∧ e_1` coefficient of `ω_D` for `b2` is `−d_1 = −2`. -/
theorem omegaD_b2 :
    exteriorPower.pairingDual ℤ _ 2 (exteriorPower.ιMulti ℤ 2
      ![b2.toFeedLattice.doubleBasis.coord (.inr 1), b2.toFeedLattice.doubleBasis.coord (.inl 1)])
      b2.toFeedLattice.omegaD = -2 := by
  simp only [omegaD, map_neg, map_sub, map_add, pair_smul_ιMulti, coord_basis, Fin.sum_univ_two,
    toFeed_toFeedLattice, b2L_d, b2_ε]
  norm_num [max_def, Sum.inl_ne_inr, Sum.inr_ne_inl]

/-- `p*(e_i) = ∑_k ε_ik f_k` (FG (27)(i)). -/
theorem pStar_basis {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (i : I) :
    L.pStar (L.basis i) = ∑ k, L.toFeed.ε i k • L.quasidualBasis k := by
  refine Subtype.ext (L.basis.ext fun k => ?_)
  obtain ⟨n, hn⟩ := L.integral i k
  have hd : (L.d k : ℚ) ≠ 0 := by exact_mod_cast (L.d_pos k).ne'
  simp only [pStar_coe, Submodule.coe_sum, Submodule.coe_smul, quasidualBasis_coe]
  simp only [toFeed, Matrix.of_apply, quasidual, LinearMap.coe_sum, LinearMap.coe_smul,
    LinearMap.coe_comp, zsmul_eq_mul, Algebra.mul_smul_comm, Finset.sum_apply, Pi.smul_apply,
    Pi.mul_apply, Pi.intCast_apply, Function.comp_apply, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, Algebra.linearMap_apply, algebraMap_int_eq,
    MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero, smul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hn, Int.floor_intCast]
  rw [← hn]; field_simp

/-- `ε̃_ij = d_i ε_ij` is skew, so `ε̃_ij = [ε̃_ij]₊ − [ε̃_ji]₊`. -/
theorem d_mul_ε_eq_max_sub_max {I Λ : Type} [Fintype I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (i j : I) :
    L.d i * L.toFeed.ε i j = max (L.d i * L.toFeed.ε i j) 0 - max (L.d j * L.toFeed.ε j i) 0 := by
  have h := L.toFeed.skew i j
  have : L.d j * L.toFeed.ε j i = -(L.d i * L.toFeed.ε i j) := by
    simp only [toFeed] at h ⊢; linarith
  rw [this]; omega

/-- Characterisation (FG (32)): `ϕ*(ω_D) = ω_X − ω^o_X`, where `ω_X` is `ω*_X` on the first summand
of `Λ*_X ⊕ Λ*_X` and `ω^o_X` its copy on the second. This pins the `p*` block of `ϕ*`. -/
theorem phiStar_omegaD {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) :
    exteriorPower.map 2 L.phiStar L.omegaD =
      exteriorPower.map 2 (LinearMap.inl ℤ _ _) L.omegaStarX - L.omegaO := by
  apply Subtype.val_injective
  simp only [omegaD, omegaStarX, omegaO, map_sub, map_neg, map_sum, map_smul,
    exteriorPower.map_apply_ιMulti, Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_sum,
    Submodule.coe_smul, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one]
  set c : I → I → ℤ := fun i j => max (L.d i * L.toFeed.ε i j) 0 with hc
  set u : I → ExteriorAlgebra ℤ (L.dualLattice × L.dualLattice) :=
    fun i => ExteriorAlgebra.ι ℤ (LinearMap.inl ℤ _ _ (L.quasidualBasis i)) with hu
  set v : I → ExteriorAlgebra ℤ (L.dualLattice × L.dualLattice) :=
    fun i => ExteriorAlgebra.ι ℤ (LinearMap.inr ℤ _ _ (L.quasidualBasis i)) with hv
  have hanti : ∀ x y : L.dualLattice × L.dualLattice,
      ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y =
        -(ExteriorAlgebra.ι ℤ y * ExteriorAlgebra.ι ℤ x) :=
    fun x y => eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
  have hf : ∀ i, ExteriorAlgebra.ι ℤ (L.phiStar (L.doubleBasis (.inr i))) = -u i + v i := by
    intro i
    have : L.phiStar (L.doubleBasis (.inr i)) =
        -LinearMap.inl ℤ _ _ (L.quasidualBasis i) + LinearMap.inr ℤ _ _ (L.quasidualBasis i) := by
      rw [doubleBasis_inr, phiStar_dual]; ext <;> simp
    rw [this, map_add, map_neg]
  have he : ∀ i, ExteriorAlgebra.ι ℤ (L.phiStar (L.doubleBasis (.inl i))) =
      ∑ k, L.toFeed.ε i k • u k := by
    intro i
    have : L.phiStar (L.doubleBasis (.inl i)) = LinearMap.inl ℤ _ _ (L.pStar (L.basis i)) := by
      rw [doubleBasis_inl]; ext <;> simp [phiStar]
    rw [this, pStar_basis, map_sum, map_sum]
    simp only [map_zsmul, hu]
  have h2 : ∑ i, L.d i • ((-u i + v i) * ∑ k, L.toFeed.ε i k • u k) =
      ∑ i, ∑ j, c i j • ((-u i + v i) * u j) - ∑ i, ∑ j, c j i • ((-u i + v i) * u j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_smul, d_mul_ε_eq_max_sub_max, sub_smul]
  have key : ∀ i j, -(c i j • ((-u i + v i) * (-u j + v j))) -
      (c i j • ((-u i + v i) * u j) - c i j • ((-u j + v j) * u i)) =
      c i j • (u i * u j) - c i j • (v i * v j) := by
    intro i j
    have h1 : u j * u i = -(u i * u j) := hanti _ _
    have h3 : v j * u i = -(u i * v j) := hanti _ _
    have : -((-u i + v i) * (-u j + v j)) - ((-u i + v i) * u j - (-u j + v j) * u i) =
        u i * u j - v i * v j := by
      simp only [mul_add, add_mul, neg_mul, mul_neg, neg_neg, h1, h3]; abel
    rw [← smul_neg, ← smul_sub, ← smul_sub, this, smul_sub]
  simp only [hf, he]
  rw [h2, Finset.sum_comm (f := fun i j => c j i • ((-u i + v i) * u j))]
  calc _ = ∑ i, ∑ j, (-(c i j • ((-u i + v i) * (-u j + v j))) -
        (c i j • ((-u i + v i) * u j) - c i j • ((-u j + v j) * u i))) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; rfl
    _ = _ := by simp only [key, Finset.sum_sub_distrib]; rfl

/-- Test (FG (30)): for `b2`, `(e_1, f_1)_D = d_1⁻¹ = 1/2` and
`(e_0, e_1)_D = (e_0, e_1)_X = 1`. -/
theorem formD_b2 :
    b2.toFeedLattice.formD (b2.toFeedLattice.doubleBasis (.inl 1))
        (b2.toFeedLattice.doubleBasis (.inr 1)) = 1 / 2 ∧
      b2.toFeedLattice.formD (b2.toFeedLattice.doubleBasis (.inl 0))
        (b2.toFeedLattice.doubleBasis (.inl 1)) = 1 := by
  constructor
  · rw [doubleBasis_inl, doubleBasis_inr]
    norm_num [formD, quasidualBasis_coe, quasidual_basis, b2L_d]
  · rw [doubleBasis_inl, doubleBasis_inl]
    norm_num [formD, b2L_basis, Pi.basisFun_apply, b2L_form]

/-- Characterisation: `(∗,∗)_D` is skew-symmetric. -/
theorem formD_skew {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (a b : L.DoubleLattice) : L.formD a b = -L.formD b a := by
  simp only [formD, LinearMap.mk₂_apply, L.form_skew a.1 b.1]; ring

/-- Characterisation (FG (29), (30), Lemma 2.4, in coordinates): `(∗,∗)_D` is the form dual to
`ω_D`. For `b2` (`d = (1, 2)`), the Gram matrix `B_ac = (v_a, v_c)_D` of `(∗,∗)_D` in the basis
`v = {e_i, f_j}` times the coefficient matrix `W_cb = ⟨v∨_c ∧ v∨_b, ω_D⟩` of `ω_D` is `BW = −1`.
This pins every block of `ω_D`, including the `ε̃ f ∧ f` block. -/
theorem formD_omegaD_b2 (a b : Fin 2 ⊕ Fin 2) :
    ∑ c, b2.toFeedLattice.formD (b2.toFeedLattice.doubleBasis a)
        (b2.toFeedLattice.doubleBasis c) *
        ((exteriorPower.pairingDual ℤ _ 2 (exteriorPower.ιMulti ℤ 2
          ![b2.toFeedLattice.doubleBasis.coord c, b2.toFeedLattice.doubleBasis.coord b])
          b2.toFeedLattice.omegaD : ℤ) : ℚ) = if a = b then -1 else 0 := by
  simp only [omegaD, map_neg, map_sub, map_add, pair_smul_ιMulti, coord_basis,
    Fin.sum_univ_two, Fintype.sum_sum_type, toFeed_toFeedLattice, b2L_d, b2_ε]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
  simp only [doubleBasis_inl, doubleBasis_inr, formD, LinearMap.mk₂_apply, quasidualBasis_coe,
    b2L_basis, Pi.basisFun_apply, b2L_form, b2L_quasidual, reduceCtorEq, Sum.inl.injEq,
    Sum.inr.injEq] <;>
    norm_num [max_def, Pi.single_apply]

/-- For `a2`, `μ_1` gives `e'_0 = e_0 + [ε_01]₊ e_1 = e_0 + e_1`, `e'_1 = −e_1`, and `μ_0`
gives `e'_1 = e_1 + [ε_10]₊ e_0 = e_1`. -/
theorem mutatedBasis_a2 :
    a2.toFeedLattice.mutatedBasis 1 0 = Pi.single 0 1 + Pi.single 1 1 ∧
      a2.toFeedLattice.mutatedBasis 1 1 = -Pi.single 1 1 ∧
      a2.toFeedLattice.mutatedBasis 0 1 = Pi.single 1 1 := by
  have hb : a2.toFeedLattice.basis = Pi.basisFun ℤ (Fin 2) := rfl
  simp only [mutatedBasis, mutationAut, Basis.map_apply, LinearEquiv.coe_ofInvolutive,
    Basis.constr_basis, toFeed_toFeedLattice, hb]
  norm_num [a2_ε, Pi.basisFun_apply, max_def]

/-- Characterisation (FG Lemma 2.7): the Gram matrix of the mutated basis is the mutated exchange
matrix, `d_j (e'_i, e'_j)_X = (μ_k ε)_ij`, for `b2` (`d = (1, 2)`) in both directions `k`. -/
theorem mutatedBasis_gram_b2 (k i j : Fin 2) :
    (b2.toFeedLattice.d j : ℚ) *
        b2.toFeedLattice.form (b2.toFeedLattice.mutatedBasis k i)
          (b2.toFeedLattice.mutatedBasis k j) =
      (b2.toFeedLattice.toFeed.mutate k).ε i j := by
  simp only [mutatedBasis, mutationAut, Basis.map_apply, LinearEquiv.coe_ofInvolutive,
    toFeed_toFeedLattice, b2L_basis, b2L_d, Basis.constr_basis, b2L_form]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Feed.mutate, b2, Pi.basisFun_apply, max_def]

/-- Characterisation (FG (38)): the character map `p*` pulls the coordinate `X_0` of `X_i` back to
`A_1^{ε_01} = A_1²` on `A_i`, for `b2`. -/
theorem pullback_X_b2 :
    AddMonoidAlgebra.mapDomain b2.toFeedLattice.pStar
        (AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.basis 0)) =
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.quasidualBasis 1) ^ 2 := by
  have hb : b2.toFeedLattice.basis 0 = Pi.single 0 1 := by simp [Feed.toFeedLattice]
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.single_pow, hb, pStar_b2.1, one_pow]

/-- The morphism `p : A_i → X_i` of feed tori induced by `p* : Λ_X → Λ*_X`. -/
def torusP {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ] (L : FeedLattice I Λ) :
    L.torusA ⟶ L.torusX :=
  torusOfLattice.map L.pStar.toAddMonoidHom

/-- The involution `i : D_i → D_i` of the feed torus induced by `i* : Λ_D → Λ_D`. -/
def torusI {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ] (L : FeedLattice I Λ) :
    L.torusD ⟶ L.torusD :=
  torusOfLattice.map L.iStar.toAddMonoidHom

/-- Test (FG (38)): the map of tori `p : A_i → X_i` pulls the coordinate `X_0` back to
`A_1^{ε_01} = A_1²`, for `b2`; read on the Hopf algebra map `ℤ[Λ_X] → ℤ[Λ*_X]` that `p` is the
`Spec` of. -/
theorem torusP_b2 :
    ((hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
        (X := Opposite.op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ b2.toFeedLattice.dualLattice)))
        (Y := Opposite.op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ (Fin 2 → ℤ))))
        (torusP b2.toFeedLattice)).unop.hom
        (AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.basis 0)) =
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.quasidualBasis 1) ^ 2 := by
  rw [← pullback_X_b2]
  erw [Functor.FullyFaithful.preimage_map]
  rfl

/-- Test (FG (25), (27)(iv)): on the feed torus `D_i` of `b2`, the involution `i` pulls the
coordinate `X_0` back to `X̃_0 = X_0 B_1^{ε_01} = X_0 B_1²`. -/
theorem torusI_b2 :
    ((hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
        (X := Opposite.op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ b2.toFeedLattice.DoubleLattice)))
        (Y := Opposite.op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ b2.toFeedLattice.DoubleLattice)))
        (torusI b2.toFeedLattice)).unop.hom
        (AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.doubleBasis (.inl 0))) =
      AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.doubleBasis (.inl 0)) *
        AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.doubleBasis (.inr 1)) ^ 2 := by
  erw [Functor.FullyFaithful.preimage_map]
  have h : b2.toFeedLattice.iStar (b2.toFeedLattice.doubleBasis (.inl 0)) =
      b2.toFeedLattice.doubleBasis (.inl 0) + 2 • b2.toFeedLattice.doubleBasis (.inr 1) := by
    rw [doubleBasis_inl, doubleBasis_inr]
    refine Prod.ext (by simp [iStar]) ?_
    simp [iStar, b2L_basis, pStar_b2.1]
  show AddMonoidAlgebra.mapDomain b2.toFeedLattice.iStar
    (AddMonoidAlgebra.of' ℤ _ (b2.toFeedLattice.doubleBasis (.inl 0))) = _
  simp only [AddMonoidAlgebra.of'_apply]
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, h, one_pow, one_mul]

/-- The torus of a zero group is the trivial group scheme (its structure map to
`Spec ℤ` is an isomorphism). -/
theorem isIso_torusOfLattice_of_subsingleton (A : Type) [AddCommGroup A]
    [Subsingleton A] :
    IsIso (torusOfLattice A).X.hom := by
  have hbij : Function.Bijective (algebraMap ℤ (AddMonoidAlgebra ℤ A)) := by
    refine ⟨fun r s h => AddMonoidAlgebra.single_right_injective
      (by simpa only [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply] using h),
      fun f => ⟨f.coeff 0, AddMonoidAlgebra.coeff_injective (Finsupp.ext fun x => ?_)⟩⟩
    rw [Subsingleton.elim x 0]
    show (algebraMap ℤ (AddMonoidAlgebra ℤ A) (f.coeff 0)).coeff 0 = f.coeff 0
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have : IsIso (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ A))) :=
    (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
  show IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ A))))
  infer_instance

/-- Degenerate: in rank zero (`I = ∅`) the feed tori `X_i`, `A_i` and `D_i` are the trivial group
scheme over `Spec ℤ`. -/
theorem isIso_tori_of_isEmpty {I Λ : Type} [Fintype I] [DecidableEq I] [IsEmpty I]
    [AddCommGroup Λ] (L : FeedLattice I Λ) :
    IsIso L.torusX.X.hom ∧ IsIso L.torusA.X.hom ∧ IsIso L.torusD.X.hom := by
  have : Subsingleton Λ := L.basis.repr.toEquiv.subsingleton
  have : Subsingleton L.dualLattice := L.quasidualBasis.repr.toEquiv.subsingleton
  exact ⟨isIso_torusOfLattice_of_subsingleton _,
    isIso_torusOfLattice_of_subsingleton _,
    isIso_torusOfLattice_of_subsingleton _⟩

/-- `(∑_j c_j f_j)(e_i) = c_i / d_i`. -/
theorem sum_quasidual_basis {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (c : I → ℤ) (i : I) :
    (∑ j, c j • L.quasidual j) (L.basis i) = (c i : ℚ) * (L.d i : ℚ)⁻¹ := by
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, quasidual_basis,
    zsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- `∑_j c_j f_j` is `ℤ`-valued iff `d_i ∣ c_i` for every `i`. -/
theorem sum_quasidual_integral_iff {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (c : I → ℤ) :
    (∃ g : Λ →ₗ[ℤ] ℤ, Algebra.linearMap ℤ ℚ ∘ₗ g = ∑ j, c j • L.quasidual j) ↔
      ∀ i, c i ∈ AddSubgroup.zmultiples (L.d i) := by
  have hd : ∀ i, (L.d i : ℚ) ≠ 0 := fun i => by exact_mod_cast (L.d_pos i).ne'
  simp only [Int.mem_zmultiples_iff]
  constructor
  · rintro ⟨g, hg⟩ i
    have h := congrArg (fun φ : Λ →ₗ[ℤ] ℚ => φ (L.basis i)) hg
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast,
      sum_quasidual_basis] at h
    refine ⟨g (L.basis i), ?_⟩
    have h1 : ((c i : ℤ) : ℚ) = ((L.d i * g (L.basis i) : ℤ) : ℚ) := by
      push_cast
      rw [h, mul_comm (c i : ℚ), mul_inv_cancel_left₀ (hd i)]
    exact_mod_cast h1
  · intro h
    choose k hk using h
    refine ⟨L.basis.constr ℤ k, L.basis.ext fun i => ?_⟩
    rw [LinearMap.comp_apply, Basis.constr_basis, sum_quasidual_basis, hk]
    simp only [Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast, Int.cast_mul]
    rw [mul_comm (L.d i : ℚ), mul_inv_cancel_right₀ (hd i)]

/-- Characterisation: `d_i f_i = e∨_i`, the `ℤ`-valued coordinate functional of `e_i`, read in
`Hom(Λ_X, ℚ)`. -/
theorem d_smul_quasidual {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (i : I) :
    L.d i • L.quasidual i = Algebra.linearMap ℤ ℚ ∘ₗ L.basis.coord i := by
  refine L.basis.ext fun j => ?_
  have hd : (L.d i : ℚ) ≠ 0 := by exact_mod_cast (L.d_pos i).ne'
  rw [LinearMap.smul_apply, quasidual_basis, LinearMap.comp_apply, coord_basis]
  split_ifs <;> simp [hd]

/-- Characterisation: `φ ∈ Λ*_X` iff `d_i φ(e_i) ∈ ℤ` for every `i`. -/
theorem mem_dualLattice_iff {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (φ : Λ →ₗ[ℤ] ℚ) :
    φ ∈ L.dualLattice ↔ ∀ i, ∃ n : ℤ, (L.d i : ℚ) * φ (L.basis i) = n := by
  have hd : ∀ i, (L.d i : ℚ) ≠ 0 := fun i => by exact_mod_cast (L.d_pos i).ne'
  show φ ∈ Submodule.span ℤ (Set.range L.quasidual) ↔ _
  constructor
  · intro h i
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h
    exact ⟨c i, by rw [sum_quasidual_basis, mul_comm (c i : ℚ), mul_inv_cancel_left₀ (hd i)]⟩
  · intro h
    choose n hn using h
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨n, L.basis.ext fun i => ?_⟩
    rw [sum_quasidual_basis, ← hn, mul_comm, inv_mul_cancel_left₀ (hd i)]

/-- Characterisation: every `ℤ`-valued functional lies in `Λ*_X`, i.e. `Hom(Λ_X, ℤ) ⊆ Λ*_X`. -/
theorem intDual_mem_dualLattice {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) (g : Λ →ₗ[ℤ] ℤ) : Algebra.linearMap ℤ ℚ ∘ₗ g ∈ L.dualLattice :=
  (mem_dualLattice_iff L _).2 fun i =>
    ⟨L.d i * g (L.basis i), by simp [LinearMap.comp_apply]⟩

/-- Characterisation: when every `d_i = 1`, `Λ*_X` is exactly the image of `Hom(Λ_X, ℤ)` in
`Hom(Λ_X, ℚ)`. -/
theorem dualLattice_eq_range_of_d_eq_one {I Λ : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup Λ] (L : FeedLattice I Λ) (h : ∀ i, L.d i = 1) :
    (L.dualLattice : Set (Λ →ₗ[ℤ] ℚ)) =
      Set.range fun g : Λ →ₗ[ℤ] ℤ => Algebra.linearMap ℤ ℚ ∘ₗ g := by
  ext φ
  constructor
  · intro hφ
    choose n hn using (mem_dualLattice_iff L φ).1 hφ
    refine ⟨L.basis.constr ℤ n, L.basis.ext fun i => ?_⟩
    have := hn i
    rw [h i, Int.cast_one, one_mul] at this
    simp [this]
  · rintro ⟨g, rfl⟩
    exact intDual_mem_dualLattice L g

/-- Characterisation: every element of `Λ*_X` is `ℤ`-valued exactly when every `d_i = 1`; so
`Λ*_X` is the printed `Hom(Λ_X, ℤ)` exactly when all multipliers are `1`. -/
theorem dualLattice_integral_iff {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) :
    (∀ φ ∈ L.dualLattice, ∃ g : Λ →ₗ[ℤ] ℤ, Algebra.linearMap ℤ ℚ ∘ₗ g = φ) ↔
      ∀ i, L.d i = 1 := by
  constructor
  · intro H i
    obtain ⟨g, hg⟩ := H (L.quasidual i) (Submodule.subset_span ⟨i, rfl⟩)
    have h := congrArg (fun φ : Λ →ₗ[ℤ] ℚ => φ (L.basis i)) hg
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast,
      quasidual_basis, if_true] at h
    have hd : (L.d i : ℚ) ≠ 0 := by exact_mod_cast (L.d_pos i).ne'
    have h1 : ((L.d i * g (L.basis i) : ℤ) : ℚ) = 1 := by
      push_cast
      rw [h, mul_inv_cancel₀ hd]
    exact Int.eq_one_of_mul_eq_one_right (L.d_pos i).le (by exact_mod_cast h1)
  · intro h φ hφ
    have : φ ∈ (L.dualLattice : Set (Λ →ₗ[ℤ] ℚ)) := hφ
    rw [dualLattice_eq_range_of_d_eq_one L h] at this
    exact this

/-- Characterisation: the image of `Hom(Λ_X, ℤ)` in `Hom(Λ_X, ℚ)` has index `∏ d_i` in `Λ*_X`. -/
theorem intDual_relIndex {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) :
    (LinearMap.range (LinearMap.llcomp ℤ Λ ℤ ℚ (Algebra.linearMap ℤ ℚ) :
      (Λ →ₗ[ℤ] ℤ) →ₗ[ℤ] Λ →ₗ[ℤ] ℚ)).toAddSubgroup.relIndex L.dualLattice.toAddSubgroup =
      (∏ i, L.d i).natAbs := by
  let e : (I → ℤ) →+ L.dualLattice.toAddSubgroup :=
    L.quasidualBasis.equivFun.symm.toLinearMap.toAddMonoidHom
  have he : Function.Surjective e := L.quasidualBasis.equivFun.symm.surjective
  have key : ((LinearMap.range (LinearMap.llcomp ℤ Λ ℤ ℚ (Algebra.linearMap ℤ ℚ) :
      (Λ →ₗ[ℤ] ℤ) →ₗ[ℤ] Λ →ₗ[ℤ] ℚ)).toAddSubgroup.addSubgroupOf
        L.dualLattice.toAddSubgroup).comap e =
      AddSubgroup.pi Set.univ fun i => AddSubgroup.zmultiples (L.d i) := by
    ext c
    have hc : ((e c : L.dualLattice.toAddSubgroup) : Λ →ₗ[ℤ] ℚ) = ∑ j, c j • L.quasidual j := by
      simp only [e, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
        Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul, quasidualBasis_coe]
    simp only [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, hc,
      Submodule.mem_toAddSubgroup, LinearMap.mem_range, LinearMap.llcomp_apply',
      AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff]
    exact sum_quasidual_integral_iff L c
  rw [AddSubgroup.relIndex, ← AddSubgroup.index_comap_of_surjective _ he, key,
    AddSubgroup.index_pi]
  simp only [Int.index_zmultiples]
  exact (map_prod (⟨⟨Int.natAbs, Int.natAbs_one⟩, Int.natAbs_mul⟩ : ℤ →* ℕ) _ _).symm

/-- For `b2` (`d = (1, 2)`), the image of `Hom(Λ_X, ℤ)` has index `d_0 d_1 = 2` in
`Λ*_X`: the two lattices differ. -/
theorem intDual_relIndex_b2 :
    (LinearMap.range (LinearMap.llcomp ℤ (Fin 2 → ℤ) ℤ ℚ (Algebra.linearMap ℤ ℚ) :
      ((Fin 2 → ℤ) →ₗ[ℤ] ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℚ)).toAddSubgroup.relIndex
      b2.toFeedLattice.dualLattice.toAddSubgroup = 2 := by
  rw [intDual_relIndex, b2L_d, Fin.prod_univ_two]
  rfl

/-- Characterisation: the feed torus `X_i = Hom(Λ_X, G_m)` has rank `|I|`: its integral points
are the homomorphisms `Λ_X → {1, -1}`, and there are `2 ^ |I|` of them. -/
theorem natCard_points_torusX {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) :
    Nat.card (Spec (CommRingCat.of ℤ) ⟶ L.torusX.X.left) = 2 ^ Fintype.card I := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_points_torusOfLattice L.basis

/-- Characterisation: the feed torus `A_i = Hom(Λ*_X, G_m)` has rank `|I|`: it has `2 ^ |I|`
integral points. -/
theorem natCard_points_torusA {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) :
    Nat.card (Spec (CommRingCat.of ℤ) ⟶ L.torusA.X.left) = 2 ^ Fintype.card I := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_points_torusOfLattice L.quasidualBasis

/-- Characterisation: the feed torus `D_i = Hom(Λ_D, G_m)` has rank `2 |I|`, the sum of the ranks
of `X_i` and `A_i`: it has `4 ^ |I|` integral points. -/
theorem natCard_points_torusD {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]
    (L : FeedLattice I Λ) :
    Nat.card (Spec (CommRingCat.of ℤ) ⟶ L.torusD.X.left) = 4 ^ Fintype.card I := by
  have h : Nat.card (I ⊕ I) = 2 * Fintype.card I := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, two_mul]
  have h4 : 4 ^ Fintype.card I = 2 ^ Nat.card (I ⊕ I) := by rw [h, pow_mul]; rfl
  rw [h4]
  exact natCard_points_torusOfLattice L.doubleBasis

/-- For `b2` the tori `X_i` and `A_i` have `4` integral points and `D_i` has `16`. -/
theorem natCard_points_tori_b2 :
    Nat.card (Spec (CommRingCat.of ℤ) ⟶ b2.toFeedLattice.torusX.X.left) = 4 ∧
      Nat.card (Spec (CommRingCat.of ℤ) ⟶ b2.toFeedLattice.torusA.X.left) = 4 ∧
      Nat.card (Spec (CommRingCat.of ℤ) ⟶ b2.toFeedLattice.torusD.X.left) = 16 := by
  rw [natCard_points_torusX, natCard_points_torusA, natCard_points_torusD]
  exact ⟨rfl, rfl, rfl⟩

end ClusterAlgebra.FeedLattice.Sanity
