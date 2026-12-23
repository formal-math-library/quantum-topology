/-
Tests of the Hopf algebra `U(D, λ)`.
-/
import Canon.Published3.Hopf.CartanTypeDatum.Sanity
import Canon.Published3.Hopf.LinkedAlgebra
import Canon.Published3.QuantumGroup.IteratedQCommutator.Sanity
import Canon.Lemmas.Links3.Hopf.LinkedDatum
import Canon.Lemmas.Links3.Hopf.QuantumGroupDatum
import Canon.Lemmas.Links3.Hopf.SingleLink
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.FurtherTheorems.PointedHopf.Linked

/-!
# Tests of the Hopf algebra `U(D, λ)`

The quantum group of a semisimple Lie algebra is the Hopf algebra `U(D, λ)` of a datum with two
copies of the Dynkin diagram, with the opposite comultiplication.  For `sl₂` the relations and the
representation on the plane are written out, and for one half of the quantum group of `sl₃` the
representation on the space of dimension three.  In the Serre relations the generators act by the
adjoint action.  The Hopf algebra is `FurtherTheorems.PointedHopf.LinkedHopfAlgebra`.
-/

namespace Published3.LinkedAlgebraSanity

open _root_.QuantumGroup CartanDatum Links.CartanType Links.QuantumGroupDatum
  CartanTypeDatum.LinkedAlgebra
open scoped TensorProduct

variable {k Γ I Λ : Type*} [Field k] [CommGroup Γ] [AddCommGroup Λ] [Fintype I] [LinearOrder I]
  {C : CartanDatum I}

section Values

variable {D : CartanTypeDatum k Γ C} (l : D.LinkingParameters)

/-- The comultiplication on the generators. -/
theorem comul_x (i : I) : Coalgebra.comul (R := k) (x l i) =
    x l i ⊗ₜ 1 + ofGroup l (D.g i) ⊗ₜ x l i :=
  comulHom_x l i

/-- The elements of the group are group-like. -/
theorem isGroupLikeElem_ofGroup (g : Γ) : IsGroupLikeElem k (ofGroup l g) :=
  ⟨counitHom_ofGroup l g, comulHom_ofGroup l g⟩

/-- The antipode on the generators. -/
theorem antipode_x (i : I) :
    HopfAlgebra.antipode k (x l i) = -(ofGroup l (D.g i)⁻¹ * x l i) :=
  congrArg MulOpposite.unop (antipodeHom_x l i)

/-- **The Serre relations.**  With the adjoint action of the Hopf algebra they are
`(ad xᵢ)^(1 - aᵢⱼ) (xⱼ) = 0`. -/
theorem iterate_adjoint_eq_zero {i j : I} (hij : i ≠ j) (hc : C.component i = C.component j) :
    (Hopf.adjoint k (x l i))^[C.serreExp i j] (x l j) = 0 :=
  (QuantumGroup.IteratedQCommutatorSanity.iteratedQCommutator_eq_adjoint_iterate _ _ _ _ _
    (isGroupLikeElem_ofGroup l (D.g i)) (comul_x l i) (ofGroup_mul_x _ _) (ofGroup_mul_x _ _)
      _).symm.trans (serre hij hc)

/-- **The linking relations**, with the adjoint action of the Hopf algebra. -/
theorem adjoint_eq {i j : I} (hij : i < j) (hc : C.component i ≠ C.component j) :
    Hopf.adjoint k (x l i) (x l j) = l.scalar i j • (1 - ofGroup l (D.g i * D.g j)) :=
  (QuantumGroup.IteratedQCommutatorSanity.iteratedQCommutator_eq_adjoint_iterate _ _ _ _ _
    (isGroupLikeElem_ofGroup l (D.g i)) (comul_x l i) (ofGroup_mul_x _ _) (ofGroup_mul_x _ _)
      1).symm.trans ((Links.LinkedAlgebra.iteratedQCommutator_one ..).trans (linking hij hc))

end Values

/-- **Quantum groups.**  The quantum group is an algebra `U(D, λ)`, with the generators
`Eᵢ = xᵢ` and `Fᵢ = xᵢ' gᵢ⁻¹`, where `i'` is the second copy of the vertex `i`.  The
comultiplication of `U(D, λ)` is the opposite of that of the quantum group. -/
theorem exists_equiv_uq (hC : C.IsFiniteType) (v : kˣ) (hv : ∀ i, v ^ C.pairing i i ≠ 1)
    (R : LatticeDatum C Λ) : ∃ (D : CartanTypeDatum k (Multiplicative Λ) (double C))
      (l : D.LinkingParameters) (φ : Uq k v R ≃ₐ[k] D.LinkedAlgebra l),
      (∀ i, φ (Uq.E k v R i) = x l (.inlₗ i)) ∧
      (∀ i, φ (Uq.F k v R i) = x l (.inrₗ i) * ofGroup l (.ofAdd (-R.root i))) ∧
      (∀ μ, φ (Uq.K k v R μ) = ofGroup l (.ofAdd μ)) ∧
      ∀ u, Coalgebra.comul (R := k) (φ u) =
        Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom
          (TensorProduct.comm k _ _ (Coalgebra.comul u)) := by
  have hE := ofUq_E hC v hv R
  have hF := ofUq_F hC v hv R
  have hK := ofUq_K hC v hv R
  refine ⟨_, _, equivUq hC v hv R, hE, hF, hK,
    DFunLike.congr_fun (?_ : (Bialgebra.comulAlgHom k _).comp (ofUq hC v hv R) =
      (Algebra.TensorProduct.map (ofUq hC v hv R) (ofUq hC v hv R)).comp
        ((Algebra.TensorProduct.comm k _ _).toAlgHom.comp (Bialgebra.comulAlgHom k _)))⟩
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
  · refine (congrArg (comulHom _) (hE i)).trans ((comulHom_x _ _).trans (Eq.symm ?_))
    refine (congrArg (Algebra.TensorProduct.map _ _ ∘ Algebra.TensorProduct.comm k _ _)
      (Uq.comul_E i)).trans ?_
    simp only [Function.comp_apply, map_add, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.map_tmul, hE, hK, map_one]
    exact add_comm _ _
  · refine (congrArg (comulHom _) (hF i)).trans (Eq.symm ?_)
    refine (congrArg (Algebra.TensorProduct.map _ _ ∘ Algebra.TensorProduct.comm k _ _)
      (Uq.comul_F i)).trans ?_
    simp only [Function.comp_apply, map_add, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.map_tmul, hF, hK, map_one, map_mul]
    rw [show comulHom _ (f hC v hv R i) = f hC v hv R i ⊗ₜ 1 + t hC v hv R (R.root i) ⊗ₜ
        f hC v hv R i from comulHom_x _ _, show comulHom _ (t hC v hv R (-R.root i)) =
        t hC v hv R (-R.root i) ⊗ₜ t hC v hv R (-R.root i) from comulHom_ofGroup _ _, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, t_mul_t,
      add_neg_cancel, t_zero, add_comm]
  · refine (congrArg (comulHom _) (hK μ)).trans (Eq.symm ?_)
    refine (congrArg (Algebra.TensorProduct.map _ _ ∘ Algebra.TensorProduct.comm k _ _)
      (Uq.comul_K μ)).trans ?_
    simp only [Function.comp_apply, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.map_tmul, hK]
    exact (comulHom_ofGroup _ _).symm

section Comparison

open FurtherTheorems.PointedHopf CartanTypeDatumSanity

variable {θ : ℕ} (D : FiniteCartanDatum θ Γ k)

/-- The iterated braided commutators of `FurtherTheorems.PointedHopf` are iterated q-commutators. -/
theorem iterate_ad {A : Type*} [Ring A] [Algebra k A] (X : Fin θ → A) (G : Γ →* A)
    (hG : ∀ g i, G g * X i * G g⁻¹ = (D.χ i g : k) • X i) (i j : Fin θ) (n : ℕ) :
    (D.ad X G i)^[n] (X j) = Published3.QuantumGroup.iteratedQCommutator
      ((ofFinite D).braiding i i : k) ((ofFinite D).braiding i j) (X i) (X j) n :=
  (QuantumGroup.IteratedQCommutatorSanity.iteratedQCommutator_eq_iterate
    (MulSemiringAction.toAlgHom k A (ConjAct.toConjAct (Units.map G (toUnits (D.g i)))))
    (hG _ _) (hG _ _) n).symm

theorem mul_mul_inv_eq_smul_iff {A : Type*} [Ring A] [Algebra k A] (G : Γ →* A) (g : Γ) (c : k)
    (a : A) : G g * a * G g⁻¹ = c • a ↔ G g * a = c • (a * G g) := by
  rw [← smul_mul_assoc]
  exact Units.mul_inv_eq_iff_eq_mul (Units.map G (toUnits g))

/-- Comparison. The Hopf algebra is that of `FurtherTheorems.PointedHopf`. -/
theorem exists_equiv_linkedHopfAlgebra (l : (ofFinite D).LinkingParameters)
    (l' : D.LinkingParameters) (h : l.scalar = l'.scalar) :
    ∃ φ : (ofFinite D).LinkedAlgebra l ≃ₐc[k] LinkedHopfAlgebra l',
      (∀ i, φ (x l i) = .x l' i) ∧ ∀ g, φ (ofGroup l g) = LinkedHopfAlgebra.group l' g := by
  have hG : ∀ g i, ofGroup l g * x l i * ofGroup l g⁻¹ = (D.χ i g : k) • x l i := fun g i =>
    (mul_mul_inv_eq_smul_iff (ofGroup l) g _ _).2 (ofGroup_mul_x g i)
  have hK := LinkedHopfAlgebra.group_mul_x_mul_group (lam := l')
  let φ : (ofFinite D).LinkedAlgebra l →ₐ[k] LinkedHopfAlgebra l' :=
    lift (.x l') (LinkedHopfAlgebra.group l')
      (fun g i => (mul_mul_inv_eq_smul_iff _ g _ _).1 (hK g i))
      (fun i j hij hc => (iterate_ad D _ _ hK i j _).symm.trans
        (LinkedHopfAlgebra.iterate_ad_eq_zero hij hc))
      fun i j hij hc => by
        rw [h, ← Links.LinkedAlgebra.iteratedQCommutator_one ((ofFinite D).braiding i i : k)]
        exact (iterate_ad D _ _ hK i j 1).symm.trans (LinkedHopfAlgebra.ad_x hij hc)
  let ψ : LinkedHopfAlgebra l' →ₐ[k] (ofFinite D).LinkedAlgebra l :=
    LinkedHopfAlgebra.lift (x l) (ofGroup l) hG
      (fun i j hij hc => (iterate_ad D _ _ hG i j _).trans (serre hij hc))
      fun i j hij hc => by
        rw [← h]
        exact (iterate_ad D _ _ hG i j 1).trans
          ((Links.LinkedAlgebra.iteratedQCommutator_one ..).trans (linking hij hc))
  have hx : ∀ i, φ (x l i) = .x l' i := lift_x _ _ _ _ _
  have hg : ∀ g, φ (ofGroup l g) = LinkedHopfAlgebra.group l' g := lift_ofGroup _ _ _ _ _
  have hx' : ∀ i, ψ (.x l' i) = x l i := LinkedHopfAlgebra.lift_x _ _ _ _ _
  have hg' : ∀ g, ψ (LinkedHopfAlgebra.group l' g) = ofGroup l g :=
    LinkedHopfAlgebra.lift_group _ _ _ _ _
  refine ⟨.ofAlgEquiv (.ofAlgHom φ ψ
      (LinkedHopfAlgebra.hom_ext (fun i => (congrArg φ (hx' i)).trans (hx i))
        fun g => (congrArg φ (hg' g)).trans (hg g))
      (hom_ext (fun i => (congrArg ψ (hx i)).trans (hx' i))
        fun g => (congrArg ψ (hg g)).trans (hg' g))) (hom_ext (fun i => ?_) fun g => ?_)
      (hom_ext (fun i => ?_) fun g => ?_), hx, hg⟩
  · exact (congrArg (LinkedHopfAlgebra.counitHom l') (hx i)).trans
      ((LinkedHopfAlgebra.counitHom_x l' i).trans (counitHom_x l i).symm)
  · exact (congrArg (LinkedHopfAlgebra.counitHom l') (hg g)).trans
      ((LinkedHopfAlgebra.counitHom_group l' g).trans (counitHom_ofGroup l g).symm)
  · refine (congrArg (Algebra.TensorProduct.map φ φ) (comulHom_x l i)).trans
      (Eq.trans ?_ (congrArg (LinkedHopfAlgebra.comulHom l') (hx i)).symm)
    rw [LinkedHopfAlgebra.comulHom_x, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, hx, hg, map_one]
    rfl
  · refine (congrArg (Algebra.TensorProduct.map φ φ) (comulHom_ofGroup l g)).trans
      (Eq.trans ?_ (congrArg (LinkedHopfAlgebra.comulHom l') (hg g)).symm)
    rw [LinkedHopfAlgebra.comulHom_group, Algebra.TensorProduct.map_tmul, hg]

end Comparison

/-- The group acts on the generators by the characters: `g x₀ = 4 x₀ g` for `sl₂` at `v = 2`. -/
theorem ofGroup_mul_x_slTwo (l : rationalSlTwoDatum.LinkingParameters) :
    ofGroup l (.ofAdd 1) * x l 0 = (4 : ℚ) • (x l 0 * ofGroup l (.ofAdd 1)) := by
  refine (ofGroup_mul_x _ _).trans (congrArg (· • _) ?_)
  norm_num [rationalSlTwoDatum, slTwoDatum, datumA1A1]

theorem braiding_slTwo : (rationalSlTwoDatum.braiding 0 1 : ℚ) = 4⁻¹ := by
  norm_num [DiagonalDatum.braiding, rationalSlTwoDatum, slTwoDatum, datumA1A1]

/-- The linking relation `x₀ x₁ - x₁ x₀ / 4 = λ (1 - g ^ 2)` for `sl₂` at `v = 2`. -/
theorem linking_slTwo (l : rationalSlTwoDatum.LinkingParameters) :
    x l 0 * x l 1 - (4⁻¹ : ℚ) • (x l 1 * x l 0) = l.scalar 0 1 • (1 - ofGroup l (.ofAdd 2)) := by
  rw [← braiding_slTwo]
  exact CartanTypeDatum.LinkedAlgebra.linking zero_lt_one typeA1A1_component_zero_ne_one

/-- The group acts on the plane by the powers of the matrix with the diagonal entries `2`, `1/2`. -/
def planeGroup : Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) ℚ where
  toFun n := !![2 ^ n.toAdd, 0; 0, (2 ^ n.toAdd)⁻¹]
  map_one' := by simp [Matrix.one_fin_two]
  map_mul' m n := by simp [zpow_add₀, mul_comm]

/-- The representation of `sl₂` on the plane, for `v = 2` and `λ = (v⁻¹ - v)⁻¹`. -/
theorem exists_plane : ∃ (l : rationalSlTwoDatum.LinkingParameters)
    (φ : rationalSlTwoDatum.LinkedAlgebra l →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ),
    φ (x l 0) = !![0, 1; 0, 0] ∧ φ (x l 1) = !![0, 0; 2, 0] ∧
      φ (ofGroup l (.ofAdd 1)) = !![2, 0; 0, 2⁻¹] := by
  have h0 : ∀ n : Multiplicative ℤ, rationalSlTwoDatum.χ 0 n =
      Units.mk0 (2 : ℚ) two_ne_zero ^ n.toAdd * Units.mk0 (2 : ℚ) two_ne_zero ^ n.toAdd := fun n =>
    (congrArg (· ^ n.toAdd) (pow_two _)).trans (mul_zpow _ _ _)
  have h1 : ∀ n : Multiplicative ℤ, rationalSlTwoDatum.χ 1 n =
      (Units.mk0 (2 : ℚ) two_ne_zero ^ n.toAdd * Units.mk0 (2 : ℚ) two_ne_zero ^ n.toAdd)⁻¹ :=
    fun n => congrArg Inv.inv (h0 n)
  obtain ⟨l, hl⟩ : ∃ l : rationalSlTwoDatum.LinkingParameters, l.scalar 0 1 = -2 / 3 :=
    ⟨Links.singleLink zero_lt_one typeA1A1_component_zero_ne_one (by decide) (mul_inv_cancel _) _,
      Links.singleLink_scalar ..⟩
  refine ⟨l, lift ![!![0, 1; 0, 0], !![0, 0; 2, 0]] planeGroup
    (fun g => Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (fun i j hij hc => absurd (typeA1A1_component_injective hc) hij) (fun i j hij hc => ?_),
    lift_x .., lift_x ..,
    (lift_ofGroup ..).trans ?_⟩
  · rw [h0]
    simp [planeGroup]
  · rw [h1]
    simp [planeGroup]
    field_simp
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    have h2 : planeGroup (rationalSlTwoDatum.g 0 * rationalSlTwoDatum.g 1) = !![4, 0; 0, 4⁻¹] := by
      change planeGroup (.ofAdd (1 + 1)) = _
      norm_num [planeGroup]
    rw [hl, braiding_slTwo, h2]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num
  · simp [planeGroup]

/-- The action of the root lattice of `sl₃` on the space of dimension three. -/
def spaceGroup : Multiplicative (Fin 2 → ℤ) →* Matrix (Fin 3) (Fin 3) ℚ where
  toFun μ := .diagonal ![2 ^ (μ.toAdd 0 + μ.toAdd 1), 2 ^ (2 * μ.toAdd 1 - μ.toAdd 0), 1]
  map_one' := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp
  map_mul' μ ν := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp [← zpow_add₀] <;> ring_nf

/-- One half of the quantum group of `sl₃` acts on the space of dimension three, for `v = 2`. -/
theorem exists_space : ∃ (l : (rationalDatum (isFiniteType_typeA 2)).LinkingParameters)
    (φ : (rationalDatum (isFiniteType_typeA 2)).LinkedAlgebra l →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ),
    φ (x l 0) = .single 0 1 1 ∧ φ (x l 1) = .single 1 2 1 := by
  have hχ : ∀ (i : Fin 2) (μ : Multiplicative (Fin 2 → ℤ)),
      ((rationalDatum (isFiniteType_typeA 2)).χ i μ : ℚ) =
        2 ^ ((typeA 2).pairing 0 i * μ.toAdd 0 + (typeA 2).pairing 1 i * μ.toAdd 1) := fun i μ => by
    refine (congrArg Units.val (Fin.prod_univ_two fun l : Fin 2 =>
      (Units.mk0 (2 : ℚ) two_ne_zero ^ (typeA 2).pairing l i) ^ μ.toAdd l)).trans ?_
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  refine ⟨⟨0, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    lift ![.single 0 1 1, .single 1 2 1] spaceGroup
      (fun μ => Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_ ?_,
    lift_x .., lift_x ..⟩
  · rw [hχ, show (typeA 2).pairing 0 0 = 2 by decide, show (typeA 2).pairing 1 0 = -1 by decide]
    ext a b
    rw [Matrix.smul_apply, spaceGroup]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases a <;> fin_cases b <;> simp [← zpow_add₀]
    ring
  · rw [hχ, show (typeA 2).pairing 0 1 = -1 by decide, show (typeA 2).pairing 1 1 = 2 by decide]
    ext a b
    rw [Matrix.smul_apply, spaceGroup]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases a <;> fin_cases b <;> simp
    ring
  · intro i j hij _
    have h : ∀ (p r : ℚ) (a b : Matrix (Fin 3) (Fin 3) ℚ), a * (a * b) = 0 → a * (b * a) = 0 →
        a * b * a = 0 → b * a * a = 0 →
        Published3.QuantumGroup.iteratedQCommutator p r a b 2 = 0 := fun p r a b h1 h2 h3 h4 => by
      change a * (a * b - (r * p ^ 0) • (b * a)) -
        (r * p ^ 1) • ((a * b - (r * p ^ 0) • (b * a)) * a) = 0
      simp [mul_sub, sub_mul, h1, h2, h3, h4]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h _ _ _ _ (by simp) (by simp) (by simp) (by simp)
    · exact h _ _ _ _ (by simp) (by simp) (by simp) (by simp)
    · exact absurd rfl hij
  · intro i j hij hc
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact absurd (component_eq_of_cartan_ne_zero (by decide)) hc

end Published3.LinkedAlgebraSanity
