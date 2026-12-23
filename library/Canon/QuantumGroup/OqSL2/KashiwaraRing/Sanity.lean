/-
Tests for Kashiwara's quantized coordinate ring of `SL₂`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.CoefficientBasis
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.FunctionAlgebra
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.KashiwaraRing
import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra
import Canon.QuantumGroup.OqSL2.KashiwaraRing
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Tests for Kashiwara's quantized coordinate ring of `SL₂`

* The elements of the coordinate ring are the matrix coefficients of the finite-dimensional
  integrable representations of `U`. The character of `U` with `t ↦ -1` is not one of them.
* The product, the coproduct and the antipode of the coordinate ring are dual to those of `U`.
* The map `Φ_n` is a map of bimodules, and `a`, `b`, `c`, `d` have the expected values on `U`.
* The coordinate ring is isomorphic to `O_q(SL₂)` at `q = v⁻¹`, given by generators and relations,
  and it is the direct sum of the spaces of matrix coefficients of the modules `V(n)`.
* The elements of the coordinate ring are the linear forms in
  `QuantumGroup.QuantumSlTwo.coordinateRing`. The ring is isomorphic to the quantum function algebra
  `QuantumGroup.functionAlgebra` of type `A₁` at the parameter `v⁻¹`.
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup QuantumSlTwo WithConv

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

open kashiwaraSlTwo

namespace RingSanity

/-!
## The elements of the coordinate ring
-/

/-- Property. An element of the coordinate ring is determined by its values on `U`. -/
theorem toDual_injective : Function.Injective toDual :=
  Hopf.DualSubalgebra.val_injective coordinateSubalgebra

/-- Property. The matrix coefficient `x ↦ ξ (x w)` of a finite-dimensional integrable representation
of `U` is an element of the coordinate ring. -/
theorem exists_toDual_eq_coeff (M : Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo) (hM : IsIntegrable M.ρ)
    (w : M.V) (ξ : Module.Dual (RatFunc ℚ) M.V) :
    ∃ g : kashiwaraRing, ∀ x, toDual g x = ξ (M.ρ x w) :=
  ⟨(⟨toConv (M.coeff w ξ), Hopf.FDRep.toConv_coeff_mem_coeffSpan (P := integrableReps) hM w ξ⟩ :
    coordinateSubalgebra), fun _ => rfl⟩

/-- Property. Every element of the coordinate ring is a matrix coefficient `x ↦ ξ (x w)` of a single
finite-dimensional integrable representation of `U`. -/
theorem exists_coeff_eq_toDual (g : kashiwaraRing) :
    ∃ M : Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo, IsIntegrable M.ρ ∧
      ∃ (w : M.V) (ξ : Module.Dual (RatFunc ℚ) M.V), ∀ x, toDual g x = ξ (M.ρ x w) := by
  obtain ⟨g, hg⟩ := g
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨M, hM, w, ξ, rfl⟩ := hg
    exact ⟨M, hM, w, ξ, fun _ => rfl⟩
  | zero => exact ⟨𝟙_ _, isIntegrable_unit, 0, 0, fun _ => rfl⟩
  | smul c g hg ih =>
    obtain ⟨M, hM, w, ξ, h⟩ := ih
    exact ⟨M, hM, w, c • ξ, fun x => congrArg (c • ·) (h x)⟩
  | add g g' hg hg' ih ih' =>
    obtain ⟨M, hM, w, ξ, h⟩ := ih
    obtain ⟨N, hN, w', ξ', h'⟩ := ih'
    refine ⟨⟨M.V × N.V, Hopf.prodRep M.ρ N.ρ⟩, ?_, (w, w'), ξ.coprod ξ', fun x =>
      congrArg₂ (· + ·) (h x) (h' x)⟩
    have h1 := congrArg (Submodule.map (LinearMap.inl (RatFunc ℚ) M.V N.V)) (isIntegrable_iff.1 hM)
    have h2 := congrArg (Submodule.map (LinearMap.inr (RatFunc ℚ) M.V N.V)) (isIntegrable_iff.1 hN)
    rw [Submodule.map_span, Submodule.map_top] at h1 h2
    rw [isIntegrable_iff, eq_top_iff, ← LinearMap.sup_range_inl_inr, ← h1, ← h2, sup_le_iff]
    constructor
    · refine Submodule.span_mono ?_
      rintro _ ⟨y, ⟨m, hy⟩, rfl⟩
      exact ⟨m, Prod.ext hy (by simp)⟩
    · refine Submodule.span_mono ?_
      rintro _ ⟨y, ⟨m, hy⟩, rfl⟩
      exact ⟨m, Prod.ext (by simp) hy⟩

/-- Property. Every element of the coordinate ring vanishes on the multiples of a product of factors
`t - v ^ m`. -/
theorem exists_toDual_prod_mul_eq_zero (g : kashiwaraRing) :
    ∃ s : Multiset ℤ, ∀ x, toDual g (Polynomial.aeval t
      (s.map fun m => Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ m)).prod * x) = 0 := by
  obtain ⟨M, hM, w, ξ, h⟩ := exists_coeff_eq_toDual g
  obtain ⟨s, hs⟩ : ∃ s : Multiset ℤ, Polynomial.aeval (M.ρ t)
      (s.map fun m => Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ m)).prod = 0 := by
    obtain ⟨ι, _, b, m, hm⟩ := hM.exists_basis
    refine ⟨Finset.univ.val.map m, b.ext fun i => ?_⟩
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hm i), Multiset.map_map,
      Polynomial.eval_multiset_prod, Multiset.prod_eq_zero, zero_smul, LinearMap.zero_apply]
    rw [Multiset.map_map]
    exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, by simp⟩
  refine ⟨s, fun x => ?_⟩
  rw [h, map_mul, ← Polynomial.aeval_algHom_apply, hs, zero_mul, LinearMap.zero_apply, map_zero]

/-- Non-example. The algebra map `χ : U → ℚ(v)` that kills `e` and `f` and sends `t` to `-1` is a
matrix coefficient of a one-dimensional representation, but it is not an element of the coordinate
ring, because `-1` is no power of `v`. -/
theorem exists_character_not_mem :
    ∃ χ : kashiwaraSlTwo →ₐ[RatFunc ℚ] RatFunc ℚ, χ e = 0 ∧ χ f = 0 ∧ χ t = -1 ∧
      ¬ ∃ g : kashiwaraRing, ∀ x, toDual g x = χ x := by
  let χ := lift (genericParameter ℚ) (0 : RatFunc ℚ) 0 (-1) (-1) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have he : χ (E (genericParameter ℚ)) = 0 := lift_E ..
  have hf : χ (F (genericParameter ℚ)) = 0 := lift_F ..
  have ht : χ (K (genericParameter ℚ)) = -1 := lift_K ..
  refine ⟨χ.comp ofAlgebra.symm.toAlgHom, he, hf, ht, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨s, hs⟩ := exists_toDual_prod_mul_eq_zero g
  have h := hs 1
  rw [mul_one, hg, ← Polynomial.aeval_algHom_apply,
    show (χ.comp ofAlgebra.symm.toAlgHom) t = -1 from ht, Polynomial.coe_aeval_eq_eval,
    Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h
  obtain ⟨m, -, hm⟩ := Multiset.mem_map.1 h
  have h1 : (RatFunc.X : RatFunc ℚ) ^ m = -1 := by
    rw [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hm
    exact hm.symm
  have h2 : genericParameter ℚ ^ (m + m) = 1 := by
    refine Units.ext ?_
    rw [Units.val_zpow_eq_zpow_val, zpow_add₀ (genericParameter ℚ).ne_zero]
    change (RatFunc.X : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ m = 1
    rw [h1, neg_mul_neg, one_mul]
  have h3 : m = 0 := by
    have := genericParameter_rat_zpow_eq_one _ h2
    omega
  rw [h3, zpow_zero] at h1
  norm_num at h1

/-!
## The Hopf algebra structure of the coordinate ring
-/

/-- Value. The product of the coordinate ring is dual to Kashiwara's coproduct:
`(g h)(e) = g(e) h(t⁻¹) + g(1) h(e)`, `(g h)(f) = g(f) h(1) + g(t) h(f)`,
`(g h)(t) = g(t) h(t)`. -/
theorem toDual_mul_generators (g h : kashiwaraRing) :
    toDual (g * h) e = toDual g e * toDual h tinv + toDual g 1 * toDual h e ∧
      toDual (g * h) f = toDual g f * toDual h 1 + toDual g t * toDual h f ∧
        toDual (g * h) t = toDual g t * toDual h t := by
  have key : ∀ x, toDual (g * h) x = LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ)
      (TensorProduct.map (toDual g) (toDual h) (Coalgebra.comul x)) := fun _ => rfl
  have he : Coalgebra.comul (R := RatFunc ℚ) e = e ⊗ₜ tinv + 1 ⊗ₜ e :=
    comulHom_E (genericParameter ℚ)
  have hf : Coalgebra.comul (R := RatFunc ℚ) f = f ⊗ₜ 1 + t ⊗ₜ f := comulHom_F (genericParameter ℚ)
  have ht := isGroupLikeElem_t.comul_eq_tmul_self
  refine ⟨?_, ?_, ?_⟩
  · rw [key, he, map_add, map_add]
    rfl
  · rw [key, hf, map_add, map_add]
    rfl
  · rw [key, ht]
    rfl

/-- Value. The unit of the coordinate ring is the counit of `U`. -/
theorem toDual_one (x : kashiwaraSlTwo) :
    toDual 1 x = Coalgebra.counit (R := RatFunc ℚ) x := rfl

/-- Property. The coproduct of the coordinate ring is dual to the product of `U`: if
`g (x y) = ∑ aᵢ(x) bᵢ(y)` for all `x` and `y`, then the coproduct of `g` is `∑ aᵢ ⊗ bᵢ`. -/
theorem comul_eq_sum {ι : Type*} (s : Finset ι) (g : kashiwaraRing) (a b : ι → kashiwaraRing)
    (h : ∀ x y, toDual g (x * y) = ∑ i ∈ s, toDual (a i) x * toDual (b i) y) :
    Coalgebra.comul (R := RatFunc ℚ) g = ∑ i ∈ s, a i ⊗ₜ b i := by
  refine Hopf.DualSubalgebra.comul_eq (Hopf.FDRep.isClosed_coeffSubalgebra (P := integrableReps)
    fun _ => isIntegrable_dual)
    fun x y => ?_
  refine Eq.trans ?_ (h x y).symm
  refine (congrArg (fun l : Module.Dual (RatFunc ℚ) (kashiwaraSlTwo ⊗[RatFunc ℚ] kashiwaraSlTwo) =>
    l (x ⊗ₜ y)) (map_sum (Hopf.DualSubalgebra.tensor coordinateSubalgebra) _ s)).trans ?_
  rw [LinearMap.sum_apply]
  rfl

/-- Value. The counit of the coordinate ring is the evaluation at `1`. -/
theorem counit_apply (g : kashiwaraRing) : Coalgebra.counit (R := RatFunc ℚ) g = toDual g 1 := rfl

/-- Value. The antipode of the coordinate ring is dual to the antipode of `U`. -/
theorem toDual_antipode (g : kashiwaraRing) (x : kashiwaraSlTwo) :
    toDual (HopfAlgebra.antipode (RatFunc ℚ) g) x =
      toDual g (HopfAlgebra.antipode (RatFunc ℚ) x) :=
  Hopf.DualSubalgebra.val_antipode (Hopf.FDRep.isClosed_coeffSubalgebra (P := integrableReps)
    fun _ => isIntegrable_dual) g x

/-!
## The matrix coefficients of `V(n)`
-/

/-- Value. The map `Φ_n` sends `ξ ⊗ w` to the linear form `x ↦ ξ (x w)`, for the module `V(n)` with
its basis `f^(k) u`. -/
theorem toDual_matrixCoefficient (n : ℕ) (ξ : Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ))
    (w : Fin n.succ → RatFunc ℚ) (x : QuantumSlTwo (genericParameter ℚ)) :
    toDual (matrixCoefficient n (ξ ⊗ₜ w)) (ofAlgebra x) = ξ ((simpleRep n x).mulVec w) := rfl

/-- The matrix coefficient of the `k`-th coordinate form and the `l`-th basis vector of `V(n)` is
the entry `(k, l)` of the matrix of an element of `U`. -/
theorem toDual_matrixCoefficient_proj_single (n : ℕ) (k l : Fin n.succ)
    (x : QuantumSlTwo (genericParameter ℚ)) :
    toDual (matrixCoefficient n (LinearMap.proj k ⊗ₜ Pi.single l 1)) (ofAlgebra x) =
      simpleRep n x k l := by
  rw [toDual_matrixCoefficient, Matrix.mulVec_single_one]
  rfl

/-- Value. In the basis `f^(l) u`, `0 ≤ l ≤ n`, of `V(n)` the generators of `U` act by
`e f^(l) u = [n - l + 1] f^(l - 1) u`, `f f^(l) u = [l + 1] f^(l + 1) u` and
`t f^(l) u = v^(n - 2 l) f^(l) u`. -/
theorem toDual_matrixCoefficient_generators (n : ℕ) (k l : Fin n.succ) :
    toDual (matrixCoefficient n (LinearMap.proj k ⊗ₜ Pi.single l 1)) e =
        (if (l : ℕ) = k + 1 then qInt (genericParameter ℚ) (n - l + 1) else 0) ∧
      toDual (matrixCoefficient n (LinearMap.proj k ⊗ₜ Pi.single l 1)) f =
        (if (k : ℕ) = l + 1 then qInt (genericParameter ℚ) (l + 1) else 0) ∧
      toDual (matrixCoefficient n (LinearMap.proj k ⊗ₜ Pi.single l 1)) t =
        (if k = l then (RatFunc.X : RatFunc ℚ) ^ ((n : ℤ) - 2 * l) else 0) := by
  have key := toDual_matrixCoefficient_proj_single n k l
  have hE : simpleRep n (E (genericParameter ℚ)) = Sl2Weyl.E (genericParameter ℚ) n := lift_E ..
  have hF : simpleRep n (F (genericParameter ℚ)) = Sl2Weyl.F (genericParameter ℚ) n := lift_F ..
  have hK : simpleRep n (K (genericParameter ℚ)) = Sl2Weyl.K (genericParameter ℚ) n := lift_K ..
  refine ⟨(key _).trans ?_, (key _).trans ?_, (key _).trans ?_⟩
  · rw [hE, Sl2Weyl.E_apply]
    refine if_ctx_congr eq_comm (fun h => congrArg _ ?_) fun _ => rfl
    omega
  · rw [hF, Sl2Weyl.F_apply]
    refine if_ctx_congr Iff.rfl (fun h => congrArg _ ?_) fun _ => rfl
    omega
  · rw [hK, Sl2Weyl.K, Matrix.diagonal_apply]
    refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
    rw [h, Units.val_zpow_eq_zpow_val]
    rfl

/-- Value. The matrix coefficients `a`, `b`, `c`, `d` of `V(1)` in its basis `u`, `f u`. At the
unit of `U` the values are `1`, `0`, `0`, `1`, at `e` they are `0`, `1`, `0`, `0`, at `f` they are
`0`, `0`, `1`, `0`, and at `t` they are `v`, `0`, `0`, `v⁻¹`. -/
theorem toDual_matrixCoefficient_one (k l : Fin 2) :
    toDual (matrixCoefficient 1 (LinearMap.proj k ⊗ₜ Pi.single l 1)) 1 =
        (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) k l ∧
      toDual (matrixCoefficient 1 (LinearMap.proj k ⊗ₜ Pi.single l 1)) e =
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) k l ∧
      toDual (matrixCoefficient 1 (LinearMap.proj k ⊗ₜ Pi.single l 1)) f =
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) k l ∧
      toDual (matrixCoefficient 1 (LinearMap.proj k ⊗ₜ Pi.single l 1)) t =
        (!![RatFunc.X, 0; 0, RatFunc.X⁻¹] : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) k l := by
  have key := toDual_matrixCoefficient_proj_single 1 k l
  have hE : simpleRep 1 (E (genericParameter ℚ)) = Sl2Weyl.E (genericParameter ℚ) 1 := lift_E ..
  have hF : simpleRep 1 (F (genericParameter ℚ)) = Sl2Weyl.F (genericParameter ℚ) 1 := lift_F ..
  have hK : simpleRep 1 (K (genericParameter ℚ)) = Sl2Weyl.K (genericParameter ℚ) 1 := lift_K ..
  refine ⟨(key 1).trans (by rw [map_one]), (key _).trans ?_, (key _).trans ?_, (key _).trans ?_⟩
  · rw [hE]
    fin_cases k <;> fin_cases l <;> simp [Sl2Weyl.E_apply, qInt_one]
  · rw [hF]
    fin_cases k <;> fin_cases l <;> simp [Sl2Weyl.F_apply, qInt_one]
  · rw [hK]
    fin_cases k <;> fin_cases l <;> simp [Sl2Weyl.K]

/-- Property. The map `Φ_n` is a homomorphism of bimodules: `Φ_n (ξ x ⊗ y w)` is the linear form
`z ↦ Φ_n (ξ ⊗ w) (x z y)`. -/
theorem toDual_matrixCoefficient_mul (n : ℕ) (ξ : Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ))
    (w : Fin n.succ → RatFunc ℚ) (x y z : QuantumSlTwo (genericParameter ℚ)) :
    toDual (matrixCoefficient n ((ξ ∘ₗ (simpleRep n x).mulVecLin) ⊗ₜ (simpleRep n y).mulVec w))
        (ofAlgebra z) =
      toDual (matrixCoefficient n (ξ ⊗ₜ w)) (ofAlgebra (x * z * y)) := by
  rw [toDual_matrixCoefficient, toDual_matrixCoefficient, map_mul, map_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  rfl

/-- Value. The coproduct of a matrix coefficient of `V(n)` is the matrix coproduct:
`Δ Φ_n (ξ ⊗ w) = ∑ Φ_n (ξ ⊗ eᵢ) ⊗ Φ_n (eᵢ* ⊗ w)` for the basis `eᵢ = f^(i) u`. -/
theorem comul_matrixCoefficient (n : ℕ) (ξ : Module.Dual (RatFunc ℚ) (Fin n.succ → RatFunc ℚ))
    (w : Fin n.succ → RatFunc ℚ) :
    Coalgebra.comul (R := RatFunc ℚ) (matrixCoefficient n (ξ ⊗ₜ w)) =
      ∑ i, matrixCoefficient n (ξ ⊗ₜ Pi.single i 1) ⊗ₜ
        matrixCoefficient n (LinearMap.proj i ⊗ₜ w) := by
  refine comul_eq_sum _ _ _ _ fun x y => ?_
  change ξ ((simpleRep n (ofAlgebra.symm x * ofAlgebra.symm y)).mulVec w) =
    ∑ i, ξ ((simpleRep n (ofAlgebra.symm x)).mulVec (Pi.single i 1)) *
      (simpleRep n (ofAlgebra.symm y)).mulVec w i
  rw [map_mul, ← Matrix.mulVec_mulVec]
  generalize (simpleRep n (ofAlgebra.symm y)).mulVec w = u
  have h := LinearMap.pi_apply_eq_sum_univ (ξ ∘ₗ (simpleRep n (ofAlgebra.symm x)).mulVecLin) u
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_eq_mul, mul_comm, show (fun j => if i = j then (1 : RatFunc ℚ) else 0) = Pi.single i 1 by
    funext j
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl]
  rfl

/-!
## Generators and relations
-/

/-- Property (the quantum coordinate ring by generators and relations). The coordinate ring is
isomorphic, as a bialgebra, to `QuantumGroup.OqSL2` at the parameter `v⁻¹`. The isomorphism sends
the generators `a`, `b`, `c`, `d` to the matrix coefficients of `V(1)` in its basis `u`, `f u`. -/
theorem exists_bialgEquiv_oqSL2 :
    ∃ Θ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ ≃ₐc[RatFunc ℚ] kashiwaraRing,
      Θ OqSL2.a = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 0 1) ∧
      Θ OqSL2.b = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 1 1) ∧
      Θ OqSL2.c = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 0 1) ∧
      Θ OqSL2.d = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 1 1) := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_kashiwaraRing
  obtain ⟨ha, hb, hc, hd⟩ := hΦ.eq_matrixCoefficient
  have hε (i j : Fin 2) : Coalgebra.counit (R := RatFunc ℚ)
      (matrixCoefficient 1 (LinearMap.proj i ⊗ₜ Pi.single j 1)) =
        (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) i j := (toDual_matrixCoefficient_one i j).1
  have hΔ (i j : Fin 2) := comul_matrixCoefficient 1 (LinearMap.proj i) (Pi.single j 1)
  refine ⟨.ofAlgEquiv Φ (OqSL2.algHom_ext ?_ ?_ ?_ ?_) (OqSL2.algHom_ext ?_ ?_ ?_ ?_), ha, hb, hc,
    hd⟩
  · exact (congrArg _ ha).trans ((hε 0 0).trans OqSL2.counit_a.symm)
  · exact (congrArg _ hb).trans ((hε 0 1).trans OqSL2.counit_b.symm)
  · exact (congrArg _ hc).trans ((hε 1 0).trans OqSL2.counit_c.symm)
  · exact (congrArg _ hd).trans ((hε 1 1).trans OqSL2.counit_d.symm)
  · refine Eq.trans ?_ ((congrArg _ ha).trans (hΔ 0 0)).symm
    simp [OqSL2.coalgebra_comul, ha, hb, hc, Fin.sum_univ_two]
  · refine Eq.trans ?_ ((congrArg _ hb).trans (hΔ 0 1)).symm
    simp [OqSL2.coalgebra_comul, ha, hb, hd, Fin.sum_univ_two]
  · refine Eq.trans ?_ ((congrArg _ hc).trans (hΔ 1 0)).symm
    simp [OqSL2.coalgebra_comul, ha, hc, hd, Fin.sum_univ_two]
  · refine Eq.trans ?_ ((congrArg _ hd).trans (hΔ 1 1)).symm
    simp [OqSL2.coalgebra_comul, hb, hc, hd, Fin.sum_univ_two]

/-- Value. The matrix coefficients `a`, `b`, `c`, `d` of `V(1)` in its basis `u`, `f u` satisfy the
relations `a b = v b a`, `c d = v d c`, `a c = v c a`, `b d = v d b`, `b c = c b`,
`a d - v b c = 1` and `d a - v⁻¹ b c = 1`. -/
theorem relations (a b c d : kashiwaraRing)
    (ha : a = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 0 1))
    (hb : b = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 1 1))
    (hc : c = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 0 1))
    (hd : d = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 1 1)) :
    a * b = (RatFunc.X : RatFunc ℚ) • (b * a) ∧ c * d = (RatFunc.X : RatFunc ℚ) • (d * c) ∧
      a * c = (RatFunc.X : RatFunc ℚ) • (c * a) ∧ b * d = (RatFunc.X : RatFunc ℚ) • (d * b) ∧
      b * c = c * b ∧ a * d - (RatFunc.X : RatFunc ℚ) • (b * c) = 1 ∧
      d * a - (RatFunc.X : RatFunc ℚ)⁻¹ • (b * c) = 1 := by
  obtain ⟨Θ, ha', hb', hc', hd'⟩ := exists_bialgEquiv_oqSL2
  obtain rfl := ha.trans ha'.symm
  obtain rfl := hb.trans hb'.symm
  obtain rfl := hc.trans hc'.symm
  obtain rfl := hd.trans hd'.symm
  have key {x y : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹}
      (h : y * x = (genericParameter ℚ)⁻¹ • (x * y)) :
      Θ x * Θ y = (RatFunc.X : RatFunc ℚ) • (Θ y * Θ x) := by
    rw [← map_mul, ← map_mul, h, ← map_smul]
    exact congrArg Θ (smul_inv_smul (genericParameter ℚ) (x * y)).symm
  refine ⟨key OqSL2.b_mul_a, key OqSL2.d_mul_c, key OqSL2.c_mul_a, key OqSL2.d_mul_b, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, OqSL2.b_mul_c]
  · rw [← map_mul, ← map_mul, ← map_smul, ← map_sub, ← map_one Θ]
    refine congrArg Θ (Eq.trans ?_ OqSL2.a_mul_d_sub)
    rw [inv_inv]
    rfl
  · rw [← map_mul, ← map_mul, ← map_smul, ← map_sub, ← map_one Θ, OqSL2.b_mul_c]
    refine congrArg Θ (Eq.trans ?_ OqSL2.d_mul_a_sub)
    rw [Units.smul_def, Units.val_inv_eq_inv_val]
    rfl

/-- Property (the Peter–Weyl theorem). The coordinate ring is the direct sum of the images of the
maps `Φ_n`, and these maps are injective. -/
theorem bijective_toModule :
    Function.Bijective (DirectSum.toModule (RatFunc ℚ) ℕ kashiwaraRing matrixCoefficient) := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_kashiwaraRing
  exact hΦ.bijective_peterWeyl linearForm_injective
    (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 Φ.surjective)).symm
    fun _ _ _ _ => rfl

/-- Property (the space `QuantumSlTwo.coordinateRing`). The linear forms on the quantum group that
are elements of the coordinate ring are the combinations of the matrix coefficients of the simple
modules `V(n)`. -/
theorem exists_eq_iff_mem_coordinateRing
    (ξ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) :
    (∃ g : kashiwaraRing, ∀ x, g x = ξ x) ↔ ξ ∈ coordinateRing := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨Φ, hΦ⟩ := exists_algEquiv_kashiwaraRing
    obtain ⟨y, rfl⟩ := Φ.surjective g
    have h : ξ ∈ LinearMap.range (linearForm ∘ₗ Φ.toLinearMap) := ⟨y, LinearMap.ext hg⟩
    rw [hΦ.range_eq_span_weylCoeff] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨⟨n, k, l⟩, rfl⟩
    exact Submodule.subset_span ⟨n, LinearMap.proj k, Pi.single l 1,
      LinearMap.ext fun x => (congrFun (Matrix.mulVec_single_one (simpleRep n x) l) k).symm⟩
  · intro h
    have h1 : coordinateRing ≤ LinearMap.range linearForm := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨n, f, w, rfl⟩
      exact ⟨matrixCoefficient n (f ⊗ₜ w), rfl⟩
    obtain ⟨g, rfl⟩ := h1 h
    exact ⟨g, fun _ => rfl⟩

attribute [local instance] fact_isFiniteType_typeA_one fact_genericParameter_inv_pow_ne_one

/-- Property (the Hopf algebra `QuantumGroup.functionAlgebra`). The coordinate ring is the quantum
function algebra of type `A₁` at the parameter `v⁻¹`: there is an isomorphism `θ` of the quantum
groups with `e ↦ E`, `f ↦ F` and `t ↦ K⁻¹`, and `g ↦ g ∘ θ` is an isomorphism of algebras from the
quantum function algebra to the coordinate ring. -/
theorem exists_algEquiv_functionAlgebra :
    ∃ (θ : QuantumSlTwo (genericParameter ℚ) ≃ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹
        (RootDatum.rootLattice (CartanDatum.typeA 1)))
      (Θ : functionAlgebra (CartanDatum.typeA 1) (genericParameter ℚ)⁻¹ ≃ₐ[RatFunc ℚ]
        kashiwaraRing),
      θ (E (genericParameter ℚ)) = Uq.E _ _ _ 0 ∧ θ (F (genericParameter ℚ)) = Uq.F _ _ _ 0 ∧
        θ (K (genericParameter ℚ)) = Uq.K _ _ _ (-Finsupp.single 0 1) ∧
        ∀ g x, Θ g x = g.1 (θ x) :=
  ComparisonTheorems.KashiwaraBasis.exists_algEquiv_functionAlgebra

end RingSanity

end ComparisonTheorems.KashiwaraBasis

end
