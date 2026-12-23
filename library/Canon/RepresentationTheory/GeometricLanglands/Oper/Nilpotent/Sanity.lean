import Canon.Lemmas.ComplementaryLemmas.AdjointOper
import Canon.Lemmas.ComplementaryLemmas.SplitOper.Isomorphism
import Canon.RepresentationTheory.GeometricLanglands.Oper.NilpotentSingularity
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

noncomputable section OperNilpotentTests

universe u v w

open PowerSeries CategoryTheory

section Curve

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [Algebra k A]
  {E : Type w} [AddCommGroup E] [Module A E] (π : E →ₗ[A] Derivation k A A) (I : Ideal A)

/-- With no point of the divisor on the chart (`I = ⊤`), `Polar_{≤1}` is zero. -/
theorem polarLeOne_top_subsingleton : Subsingleton (PolarLeOne π ⊤) := by
  have key : ∀ z : PolarLeOne π ⊤, z = 0 := by
    intro z
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.Quotient.mk_eq_zero]
    refine LinearMap.mem_range.2 ⟨φ ∘ₗ LinearMap.codRestrict _ LinearMap.id fun x => ?_, ?_⟩
    · rw [vanishingVectorFields, Submodule.top_smul]; trivial
    · exact LinearMap.ext fun x => rfl
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- The log vector field `t∂_t` is a section of `Θ_X(-x)` on the disc `Spec ℚ⟦t⟧`. -/
theorem X_smul_derivative_mem :
    (X : ℚ⟦X⟧) • d⁄dX ℚ ∈ vanishingVectorFields ℚ (Ideal.span {(X : ℚ⟦X⟧)}) :=
  Submodule.smul_mem_smul (Ideal.mem_span_singleton_self X) Submodule.mem_top

variable [Module.Invertible A (Derivation k A A)]

/-- A regular connection restricts to `Θ_X(-x)` (`LocSys ↪ LocSys^{R.S.}`), with polar part `0`. -/
theorem exists_restrict_polarPart_eq_zero (c : HConnection π (1 : k)) :
    ∃ L : LogConnection π I, (∀ ξ, L.toLinearMap ξ = c.toLinearMap ξ) ∧
      LogConnection.polarPart π I L c = 0 := by
  refine ⟨⟨c.toLinearMap ∘ₗ (vanishingVectorFields k I).subtype, ?_⟩, fun _ => rfl, ?_⟩
  · refine LinearMap.ext fun ξ => ?_
    simpa using LinearMap.congr_fun c.anchor_comp ξ
  · rw [LogConnection.polarPart, Submodule.Quotient.mk_eq_zero]
    exact ⟨0, by ext; simp⟩

/-- The polar part does not depend on the regular reference connection `∇'`. -/
theorem polarPart_indep (L : LogConnection π I) (c₁ c₂ : HConnection π (1 : k)) :
    LogConnection.polarPart π I L c₁ = LogConnection.polarPart π I L c₂ := by
  rw [LogConnection.polarPart, LogConnection.polarPart, Submodule.Quotient.eq]
  refine LinearMap.mem_range.2 ⟨LinearMap.codRestrict _ (c₂.toLinearMap - c₁.toLinearMap)
    fun ξ => ?_, ?_⟩
  · have h₁ := LinearMap.congr_fun c₁.anchor_comp ξ
    have h₂ := LinearMap.congr_fun c₂.anchor_comp ξ
    simp_all
  · refine LinearMap.ext fun ξ => Subtype.ext ?_
    show c₂.toLinearMap ξ - c₁.toLinearMap ξ =
      (L.toLinearMap ξ - c₁.toLinearMap ξ) - (L.toLinearMap ξ - c₂.toLinearMap ξ)
    abel

end Curve

section OperIso

open AlgebraicGeometry

variable {k A H P : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing H]
  [HopfAlgebra k H] [CommRing P] [Algebra k P] [Algebra A P] [IsScalarTower k A P]
  {F : AffineTorsor k A P H} [Module.Invertible A (Derivation k A A)] {I : Ideal H}
  {ι ι' : Type*} {O : Oper F I ι} {O' : Oper F I ι'}

/-- An isomorphism of opers over the identity of `F` forces equal connections. -/
theorem Oper.Iso.conn_eq (f : Oper.Iso O O') (hf : ∀ p, f.toEquiv p = p) :
    O.toLinearMap = O'.toLinearMap :=
  LinearMap.ext fun ξ => Subtype.ext <| Derivation.ext fun p => by
    have := f.map_conn ξ p
    rwa [hf, hf] at this

/-- An isomorphism of opers over the identity of `F` forces equal `B`-reductions. -/
theorem Oper.Iso.ideal_eq (f : Oper.Iso O O') (hf : ∀ p, f.toEquiv p = p) :
    O.bBundle.ideal = O'.bBundle.ideal :=
  Ideal.ext fun p => by rw [← f.mem_ideal p, hf]

end OperIso

section TorusOper

open ComplementaryLemmas ComplementaryLemmas.TrivialTorsor ComplementaryLemmas.OperIsomorphism HopfAlgebra TensorProduct
  Polynomial

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Z : Type u} [AddCommGroup Z]
  [Module.Free ℤ Z] [Module.Finite ℤ Z] [Module.FaithfullyFlat k (AddMonoidAlgebra k Z)]

/-- Opers for a torus with characters `Z`: the connections `d + s` and `d + s'` on the trivial torsor
are isomorphic exactly when the forms differ by the logarithmic derivative of a map `u` from the
curve to the torus. -/
theorem Oper.nonempty_iso_torus_iff {A : Type w} [CommRing A] [Algebra k A]
    [Module.Invertible A (Derivation k A A)]
    {s s' : Derivation k A A →ₗ[A] A ⊗[k] PointDerivation k (AddMonoidAlgebra k Z)}
    {O O' : Oper (torsor k A (AddMonoidAlgebra k Z))
      ((torusDecomposition k Z).borelIdeal (MainEquivalence.torusBase Z)) PEmpty.{1}}
    (hO : O.toHConnection = connection 1 s) (hO' : O'.toHConnection = connection 1 s')
    (hB : O.bBundle = torusStructure k Z A) (hB' : O'.bBundle = torusStructure k Z A) :
    Nonempty (Oper.Iso O O') ↔ ∃ u : Multiplicative Z →* Aˣ, ∀ (ξ : Derivation k A A) (z : Z),
      ξ (u (.ofAdd z) : A) = (form (s ξ) (AddMonoidAlgebra.single z 1) -
        form (s' ξ) (AddMonoidAlgebra.single z 1)) * u (.ofAdd z) :=
  nonempty_iso_iff hO hO' hB hB'

variable (k Z) in
/-- On the affine line the opers `d + l dx` for `l` in the Lie algebra of a torus are pairwise not
isomorphic. -/
theorem Oper.exists_eq_of_iso_torus [Module.Invertible k[X] (Derivation k k[X] k[X])] :
    ∃ O : (Z →+ k) → Oper (torsor k k[X] (AddMonoidAlgebra k Z))
      ((torusDecomposition k Z).borelIdeal (MainEquivalence.torusBase Z)) PEmpty.{1},
      (∀ l, (O l).toHConnection = connection 1 (formOf (bijective_smul_derivative k)
        (1 ⊗ₜ torusLie (BialgHom.id k (AddMonoidAlgebra k Z)) l))) ∧
      ∀ l l', Nonempty (Oper.Iso (O l) (O l')) → l = l' :=
  exists_eq_of_iso k Z

end TorusOper

namespace BorelGaugeDatum

open ComplementaryLemmas ComplementaryLemmas.AdjointOper TensorProduct LieAlgebra.Sl2Chevalley

section

variable (k : Type*) [Field k] [CharZero k] {R : Type*} [CommRing R] [Algebra k R]

/-- For `𝔤 = 𝔰𝔩₂` the group `B(S)` is the Borel subgroup of `PGL₂`: the conjugations by the matrices
with rows `a, b` and `0, 1`. -/
theorem mem_arcBorel_sl_two_iff {S : Type*} [CommRing S] [Algebra k S]
    (g : LinearMap.GeneralLinearGroup S (S ⊗[k] LieAlgebra.SpecialLinear.sl (Fin 2) k)) :
    g ∈ (slTwoDatum k).arcBorel S ↔ ∃ (a : Sˣ) (b : S), g = adj k a b :=
  ⟨exists_eq_adj k, by rintro ⟨a, b, rfl⟩; exact adj_mem k a b⟩

/-- For `𝔤 = 𝔰𝔩₂` every nilpotent oper is `t∂_t + t f + v(t) e` for exactly one series `v`. -/
theorem bijective_nilpOper_sl_two [IsReduced R] : Function.Bijective fun v : R⟦X⟧ =>
    (Quot.mk _ (normalForm k v) : (slTwoDatum k).NilpOper R) :=
  bijective_normalForm k

/-- `t∂_t + t f` and `t∂_t + u t f` are the same oper for every unit `u`, whether `u` is a square or
not: the group is `PGL₂`, not `SL₂`. -/
theorem gaugeRel_sl_two_unit (u : Rˣ) :
    GaugeRel (⟨basis k, inferInstance, inferInstance⟩ : BorelGaugeDatum Unit (cartan k))
      ((X : R⟦X⟧) ⊗ₜ f k) ((C (u : R) * X) ⊗ₜ[k] f k) := by
  have h (s : R⟦X⟧) : s ⊗ₜ[k] f k = comb k s 0 0 := tmul_f k s ()
  rw [h, h]
  exact gaugeRel_unit k u

/-- `t∂_t + t f + h` is not a nilpotent oper: its residue `h` is not nilpotent. -/
theorem lambdaNilpForm_q_ne_h [IsReduced R] [Nontrivial R]
    (F : (slTwoDatum k).LambdaNilpForm R 1) : F.q ≠ comb k 0 1 0 := fun h => by
  have hF := F.isNilpotent_residue
  rw [operMatrix_eq k _ h, rTensor_comb, Pi.one_apply, pow_one, map_mul, constantCoeff_X, zero_mul,
    map_one, isNilpotent_ad_iff] at hF
  exact one_ne_zero hF

/-- The residue of `t∂_t + t f + v(t) e` is the class of `v(0) e` in `𝔫/B`, that is, of `v(0)` up to
units. -/
theorem nilpResidue_sl_two_eq_iff [IsReduced R] (v w : R⟦X⟧) :
    (slTwoDatum k).nilpResidue R (Quot.mk _ (normalForm k v)) =
      (slTwoDatum k).nilpResidue R (Quot.mk _ (normalForm k w)) ↔
        ∃ a : Rˣ, a * constantCoeff v = constantCoeff w := by
  have hr (v : R⟦X⟧) : (atZero k R).toLinearMap.rTensor _
      (operMatrix (normalForm k v).toOperForm) = comb k 0 0 (constantCoeff v) := by
    rw [operMatrix_normalForm, rTensor_comb, constantCoeff_X, map_zero]
  have he : Equivalence fun x y : (slTwoDatum k).residueLocus R 1 =>
      ∃ g ∈ (slTwoDatum k).arcBorel R, g.1 (x : R ⊗[k] _) = y :=
    { refl x := ⟨1, one_mem _, rfl⟩
      symm := by
        rintro x y ⟨g, hg, h⟩
        exact ⟨g⁻¹, inv_mem hg, by rw [← h]; exact LinearMap.congr_fun g.inv_mul _⟩
      trans := by
        rintro x y z ⟨g, hg, h⟩ ⟨g', hg', h'⟩
        exact ⟨g' * g, mul_mem hg' hg, by rw [← h', ← h]; rfl⟩ }
  refine (Quot.eq.trans he.eqvGen_iff).trans ?_
  dsimp only
  rw [hr, hr]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨a, b, rfl⟩ := exists_eq_adj k hg
    refine ⟨a, ?_⟩
    have h' := (adjEnd_comb k a b 0 0 (constantCoeff v)).symm.trans h
    rw [comb_eq_iff] at h'
    linear_combination h'.2.2
  · rintro ⟨a, h⟩
    refine ⟨adj k a 0, adj_mem k _ _, (adjEnd_comb k a 0 0 0 (constantCoeff v)).trans ?_⟩
    rw [comb_eq_iff]
    exact ⟨by ring, by ring, by linear_combination h⟩

end

section

variable (k : Type u) [Field k] [CharZero k] {m : ℕ}

/-- The connection of a nilpotent `PGL₂`-oper in matrices. -/
def ofNilpOperForm (Q : AlgebraicGeometry.NilpOperForm k m) :
    (slTwoDatum k).LambdaNilpForm k fun _ => m + 1 where
  φ _ := 1
  isUnit_φ _ := by rw [map_one]; exact isUnit_one
  q := comb k 0 (Q.form 0 0) (Q.form 0 1)
  q_mem := (comb_mem_borel_iff k _ _ _).2 rfl
  isNilpotent_residue := by
    rw [operMatrix_eq k _ rfl, rTensor_comb, mul_one, map_pow, constantCoeff_X,
      zero_pow m.succ_ne_zero, isNilpotent_ad_iff, Q.constantCoeff_form_zero_zero]

/-- Its coefficients. -/
theorem operMatrix_ofNilpOperForm (Q : AlgebraicGeometry.NilpOperForm k m) :
    operMatrix (ofNilpOperForm k Q).toOperForm =
      comb k (X ^ (m + 1)) (Q.form 0 0) (Q.form 0 1) := by
  rw [operMatrix_eq k _ rfl]
  congr 1
  exact mul_one _

/-- The gauge transformations that preserve the coefficient `tᵐ⁺¹` of `f`. -/
theorem gaugeRel_ofNilpOperForm_iff (Q Q' : AlgebraicGeometry.NilpOperForm k m) :
    (slTwoDatum k).GaugeRel (operMatrix (ofNilpOperForm k Q).toOperForm)
      (operMatrix (ofNilpOperForm k Q').toOperForm) ↔ ∃ b : k⟦X⟧, b +ᵥ Q = Q' := by
  have hQ (b : k⟦X⟧) : b +ᵥ Q = Q' ↔ Q'.form 0 0 = Q.form 0 0 + b * X ^ (m + 1) ∧
      Q'.form 0 1 = Q.form 0 1 + b ^ 2 * X ^ (m + 1) - X * d⁄dX k b - 2 * b * Q'.form 0 0 := by
    have h1 := Q.trace_form
    have h2 := Q'.trace_form
    rw [Matrix.trace_fin_two] at h1 h2
    constructor
    · rintro rfl
      simp only [AlgebraicGeometry.NilpOperForm.vadd_form, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.sub_apply, Q.form_one_zero]
      constructor
      · ring
      · linear_combination b * h1
    · rintro ⟨h3, h4⟩
      refine AlgebraicGeometry.NilpOperForm.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j <;>
        simp only [AlgebraicGeometry.NilpOperForm.vadd_form, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.sub_apply, Q.form_one_zero,
        Fin.zero_eta, Fin.mk_one, Q'.form_one_zero]
      · linear_combination -h3
      · linear_combination -h4 + b * h1 + 2 * b * h3
      · ring
      · linear_combination h1 - h2 + h3
  simp only [operMatrix_ofNilpOperForm, hQ]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨a, b, rfl⟩ := exists_eq_adj k hg
    obtain ⟨h1, h2, h3⟩ := (gauge_adj_iff k _ _ _ _ _ _ _ _).1 h
    obtain rfl : a = 1 := by
      rw [← Units.val_eq_one]
      exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (h1.symm.trans (mul_one _).symm)
    rw [Units.val_one, Derivation.map_one_eq_zero] at h2
    rw [inv_one, Units.val_one] at h3
    refine ⟨b, (isUnit_two k k⟦X⟧).mul_left_cancel ?_, ?_⟩
    · linear_combination h2
    · linear_combination h3
  · rintro ⟨b, h1, h2⟩
    refine ⟨adj k 1 b, adj_mem k _ _, (gauge_adj_iff k _ _ _ _ _ _ _ _).2 ⟨?_, ?_, ?_⟩⟩
    · rw [Units.val_one, mul_one]
    · rw [Units.val_one, Derivation.map_one_eq_zero, h1]
      ring
    · rw [inv_one, Units.val_one, h2]
      ring

variable (m) in
/-- Agreement with the matrix form: for `𝔤 = 𝔰𝔩₂` and the coweight with `⟨α, λ̌⟩ = m` these are the
nilpotent `PGL₂`-opers `∂_t + t^m p₋₁ + v(t) + v_∞/t` modulo `N⟦t⟧`. -/
theorem exists_equiv_coweightNilpOpers :
    ∃ e : AlgebraicGeometry.CoweightNilpOpers k m ≃ (slTwoDatum k).LambdaNilpOper k fun _ => m + 1,
      ∀ Q, e (Quotient.mk _ Q) = Quot.mk _ (ofNilpOperForm k Q) := by
  have hrel (Q Q' : AlgebraicGeometry.NilpOperForm k m) :
      (Quot.mk _ (ofNilpOperForm k Q) : (slTwoDatum k).LambdaNilpOper k fun _ => m + 1) =
        Quot.mk _ (ofNilpOperForm k Q') ↔ ∃ b : k⟦X⟧, b +ᵥ Q = Q' := by
    rw [← gaugeRel_ofNilpOperForm_iff]
    refine ⟨fun h => ?_, fun h => Quot.sound h⟩
    exact (((equivalence_gaugeRel (slTwoDatum k) (R := k)).comap fun
      F : (slTwoDatum k).LambdaNilpForm k fun _ => m + 1 =>
        operMatrix F.toOperForm).eqvGen_iff).1 (Quot.eqvGen_exact h)
  refine ⟨Equiv.ofBijective (Quotient.lift (fun Q => Quot.mk _ (ofNilpOperForm k Q))
    fun Q Q' h => ((hrel Q' Q).2 (AddAction.orbitRel_apply.1 h)).symm) ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨Q⟩ ⟨Q'⟩ h
    obtain ⟨b, hb⟩ := (hrel Q Q').1 h
    exact (Quotient.sound (AddAction.orbitRel_apply.2 ⟨b, hb⟩)).symm
  · rintro ⟨F⟩
    obtain ⟨y, z, hq⟩ : ∃ y z, F.q = comb k 0 y z := by
      have h := F.q_mem
      rw [← comb_entry k F.q, comb_mem_borel_iff] at h
      exact ⟨_, _, by rw [← h, comb_entry]⟩
    have hF := operMatrix_eq k F.toOperForm hq
    have hn := F.isNilpotent_residue
    rw [hF, rTensor_comb, map_mul, map_pow, constantCoeff_X, zero_pow m.succ_ne_zero, zero_mul,
      isNilpotent_ad_iff] at hn
    obtain ⟨a, ha⟩ := isUnit_iff_constantCoeff.2 (F.isUnit_φ ())
    obtain ⟨c, hc⟩ := (isUnit_two k k⟦X⟧).exists_right_inv
    let y' : k⟦X⟧ := y - X * (c * ((↑a⁻¹ : k⟦X⟧) * d⁄dX k (a : k⟦X⟧)))
    let Q : AlgebraicGeometry.NilpOperForm k m :=
      { form := !![y', (a : k⟦X⟧) * z; X ^ (m + 1), -y']
        trace_form := by rw [Matrix.trace_fin_two]; exact add_neg_cancel y'
        form_one_zero := rfl
        constantCoeff_form_zero_zero := by
          change constantCoeff (y - X * _) = 0
          rw [map_sub, hn, map_mul, constantCoeff_X, zero_mul, sub_zero] }
    refine ⟨Quotient.mk _ Q, (Quot.sound ⟨adj k a 0, adj_mem k _ _, ?_⟩).symm⟩
    rw [hF, operMatrix_ofNilpOperForm, gauge_adj_iff, ← ha]
    refine ⟨rfl, ?_, ?_⟩
    · change 2 * ((a : k⟦X⟧) * (y - X * (c * ((↑a⁻¹ : k⟦X⟧) * d⁄dX k (a : k⟦X⟧))))) = _
      linear_combination (-X * d⁄dX k (a : k⟦X⟧) * (a * ↑a⁻¹)) * hc -
        (X * d⁄dX k (a : k⟦X⟧)) * a.mul_inv
    · change (a : k⟦X⟧) * z = _
      rw [map_zero]
      ring

end

end BorelGaugeDatum

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {Y : CommAlgCat.{u} k ⥤ Type u}

/-- Agreement: a `Reduction` exists iff `σ` reduces to `K` in the sense of `ReducesTo` through a
descent-closed `Q`. -/
theorem PrestackTorsor.nonempty_reduction_iff (σ : PrestackTorsor G Y)
    (K : ∀ S, Subgroup (G.obj S)) : Nonempty (σ.Reduction K) ↔
      ∃ Q : ∀ S, Set (σ.total.obj S),
        (∀ {S T} (f : S ⟶ T) p, p ∈ Q S → σ.total.map f p ∈ Q T) ∧
        (∀ S g p, g ∈ K S → p ∈ Q S → σ.act S g p ∈ Q S) ∧
        (∀ S p p', p ∈ Q S → p' ∈ Q S → σ.proj.app S p = σ.proj.app S p' →
          ∃ g ∈ K S, σ.act S g p = p') ∧
        (∀ S y, ∃ (T : CommAlgCat.{u} k) (f : S ⟶ T), (f.hom : S →+* T).FaithfullyFlat ∧
          ∃ p ∈ Q T, σ.proj.app T p = Y.map f y) ∧
        ∀ {S T : CommAlgCat.{u} k} (f : S ⟶ T), (f.hom : S →+* T).FaithfullyFlat → ∀ p,
          σ.total.map f p ∈ Q T → p ∈ Q S :=
  ⟨fun ⟨r⟩ => ⟨r.carrier, r.map_mem, r.act_mem, r.transitive, r.locallyMeets, r.mem_of_map_mem⟩,
    fun ⟨Q, h₁, h₂, h₃, h₄, h₅⟩ => ⟨⟨Q, h₁, h₂, h₃, h₄, h₅⟩⟩⟩

/-- A `Reduction` is a reduction in the sense of `ReducesTo`. -/
theorem PrestackTorsor.Reduction.reducesTo {σ : PrestackTorsor G Y}
    {K : ∀ S, Subgroup (G.obj S)} (r : σ.Reduction K) : σ.ReducesTo K :=
  ⟨r.carrier, r.map_mem, r.act_mem, r.transitive, r.locallyMeets⟩

/-- `LS_{P̌⁻} → Bun_{P̌⁻}`: the bundle of a local system with a horizontal reduction reduces. -/
theorem DeRhamLocalSystem.toBundle_reducesTo {X : CommAlgCat.{u} k ⥤ Type u}
    {R : CommAlgCat.{u} k} (σ : DeRhamLocalSystem G X R) (K : ∀ S, Subgroup (G.obj S))
    (Q : σ.Reduction K) : σ.toBundle.ReducesTo K :=
  (Q.pullback (toDeRham X R)).reducesTo

end AlgebraicGeometry

namespace OperNilpSanity

open Polynomial Function AlgebraicGeometry

/-- `ξ ↦ ξ(x)`, the coordinate `Θ_{𝔸¹} → 𝒪` dual to `dx`. -/
def dX : Derivation ℚ ℚ[X] ℚ[X] →ₗ[ℚ[X]] ℚ[X] where
  toFun ξ := ξ Polynomial.X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ξ ↦ ξ(x)` is an isomorphism `Θ_{𝔸¹} → 𝒪`. -/
theorem bijective_dX : Bijective dX :=
  ⟨fun _ _ h => derivation_ext h, fun a => ⟨a • derivative', by simp [dX]⟩⟩

/-- `𝔸¹_ℚ` is a curve, `Θ_{𝔸¹} ≅ 𝒪` is a line bundle. -/
instance invertible_affineLine : Module.Invertible ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) :=
  Module.Invertible.congr (LinearEquiv.ofBijective _ bijective_dX).symm

/-- The divisor `x = 0` of `𝔸¹`, the ideal `(x)`. -/
abbrev originIdeal : Ideal ℚ[X] := Ideal.span {Polynomial.X}

/-- A vector field vanishing at `0` has `ξ(x) ∈ (x)`. -/
theorem apply_X_mem {ξ : Derivation ℚ ℚ[X] ℚ[X]}
    (hξ : ξ ∈ vanishingVectorFields ℚ originIdeal) : ξ Polynomial.X ∈ originIdeal := by
  refine Submodule.smul_induction_on
    (p := fun ξ : Derivation ℚ ℚ[X] ℚ[X] => ξ Polynomial.X ∈ originIdeal) hξ
    (fun a ha η _ => ?_) (fun _ _ h₁ h₂ => ?_)
  · rw [Derivation.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ ha
  · rw [Derivation.add_apply]
    exact Ideal.add_mem _ h₁ h₂

/-- `ξ ↦ ξ(x)/x` on `Θ_X(-0)`, the pairing with the log form `dx/x`. -/
def logDX : vanishingVectorFields ℚ originIdeal →ₗ[ℚ[X]] ℚ[X] :=
  (LinearEquiv.toSpanNonzeroSingleton ℚ[X] ℚ[X] Polynomial.X
    Polynomial.X_ne_zero).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (dX ∘ₗ Submodule.subtype _) fun ξ => apply_X_mem ξ.2

/-- `ξ(x)/x · x = ξ(x)`. -/
theorem logDX_mul_X (ξ : vanishingVectorFields ℚ originIdeal) :
    logDX ξ * Polynomial.X = (ξ : Derivation ℚ ℚ[X] ℚ[X]) Polynomial.X := by
  have h := congrArg Subtype.val
    ((LinearEquiv.toSpanNonzeroSingleton ℚ[X] ℚ[X] Polynomial.X
      Polynomial.X_ne_zero).apply_symm_apply
      ⟨dX ξ, apply_X_mem ξ.2⟩)
  exact h

/-- The connection `d + ½ dx/x` on the trivial line bundle over `𝔸¹_ℚ`, a point of
`LocSys^{R.S.}_{𝔾_m}` with a simple pole at `x = 0` and residue `½`: on the Atiyah algebroid
`Θ ⊕ 𝒪` of the trivial `𝔾_m`-torsor, `∇ ξ = (ξ, ½ ξ(x)/x)` for `ξ ∈ Θ_X(-0)`. Its horizontal
sections are `√x`, monodromy `-1`. -/
def kummerLogConnection :
    LogConnection (LinearMap.fst ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) ℚ[X]) originIdeal where
  toLinearMap := LinearMap.prod (Submodule.subtype _) (Polynomial.C (1 / 2 : ℚ) • logDX)
  anchor_comp := LinearMap.ext fun _ => rfl

/-- `d + ½ dx/x` is genuinely singular: on `x ∂_x` it takes the value `(x ∂_x, ½)`, which no
regular connection `∇'` (for which `∇'(x ∂_x) = x ∇'(∂_x)`) restricts to. -/
theorem kummerLogConnection_not_regular
    (c : HConnection (LinearMap.fst ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) ℚ[X]) (1 : ℚ)) :
    ¬ ∀ ξ, kummerLogConnection.toLinearMap ξ = c.toLinearMap ξ := by
  intro h
  let ξ : vanishingVectorFields ℚ originIdeal :=
    ⟨Polynomial.X • derivative',
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self Polynomial.X)
      Submodule.mem_top⟩
  have hξ : logDX ξ = 1 := by
    have := logDX_mul_X ξ
    simp only [ξ, Derivation.smul_apply, derivative'_apply, Polynomial.derivative_X, smul_eq_mul,
      mul_one] at this
    exact mul_right_cancel₀ Polynomial.X_ne_zero (this.trans (one_mul Polynomial.X).symm)
  have h2 := congrArg Prod.snd (h ξ)
  rw [show (ξ : Derivation ℚ ℚ[X] ℚ[X]) = Polynomial.X • derivative' from rfl,
    LinearMap.map_smul] at h2
  have h3 := congrArg (Polynomial.eval 0) h2
  simp [kummerLogConnection, hξ] at h3

/-- The trivial connection `d` on the trivial line bundle over `𝔸¹_ℚ`. -/
def trivialLineConnection :
    HConnection (LinearMap.fst ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) ℚ[X]) (1 : ℚ) where
  toLinearMap := LinearMap.prod LinearMap.id 0
  anchor_comp := LinearMap.ext fun ξ => by simp

/-- `d + ½ dx/x` has a non-zero polar part in `Polar_{≤1}` at `x = 0`, against every regular
`∇'`. -/
theorem polarPart_kummerLogConnection_ne_zero
    (c : HConnection (LinearMap.fst ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) ℚ[X]) (1 : ℚ)) :
    LogConnection.polarPart _ originIdeal kummerLogConnection c ≠ 0 := by
  intro h
  let _ : AddCommGroup (vanishingVectorFields ℚ originIdeal →ₗ[ℚ[X]]
      LinearMap.ker (LinearMap.fst ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) ℚ[X])) :=
    @LinearMap.addCommGroup _ _ _ _ _ _ _ (Submodule.addCommGroup _) _ _ _
  unfold LogConnection.polarPart at h
  obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  refine kummerLogConnection_not_regular
    ⟨c.toLinearMap + (LinearMap.ker _).subtype ∘ₗ ψ, ?_⟩ fun ξ => ?_
  · rw [LinearMap.comp_add, c.anchor_comp]
    ext ξ : 1
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.mem_ker.1 (ψ ξ).2, add_zero]
  · have h := congrArg Subtype.val (LinearMap.congr_fun hψ ξ)
    change (ψ ξ : Derivation ℚ ℚ[X] ℚ[X] × ℚ[X]) =
      kummerLogConnection.toLinearMap ξ - c.toLinearMap ξ at h
    change kummerLogConnection.toLinearMap ξ = c.toLinearMap ξ + (ψ ξ : _)
    rw [h]
    abel

/-- `Polar_{≤1}` at the point `x = 0` of `𝔸¹_ℚ` (rank one) is non-zero. -/
theorem nontrivial_polarLeOne_originIdeal :
    Nontrivial (PolarLeOne (LinearMap.fst ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) ℚ[X]) originIdeal) :=
  ⟨⟨_, 0, polarPart_kummerLogConnection_ne_zero trivialLineConnection⟩⟩

/-- `GL₂` as a group functor on commutative `ℚ`-algebras, `S ↦ GL₂(S)`. -/
def gl2Functor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj S := GrpCat.of (Matrix.GeneralLinearGroup (Fin 2) S)
  map f := GrpCat.ofHom (Units.map (f.hom.toRingHom.mapMatrix :
    Matrix (Fin 2) (Fin 2) _ →+* Matrix (Fin 2) (Fin 2) _).toMonoidHom)
  map_id S := by
    ext g i j
    rfl
  map_comp f g := by
    ext x i j
    rfl

/-- A point of `gl2Functor` as an invertible matrix. -/
abbrev toGL {S : CommAlgCat.{0} ℚ} (g : gl2Functor.obj S) : Matrix.GeneralLinearGroup (Fin 2) S :=
  g

/-- The underlying matrix of `(GL₂ f) g` is `g.map f`. -/
theorem gl2Functor_map_val {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T) (g : gl2Functor.obj S) :
    (toGL ((gl2Functor.map f).hom g) : Matrix (Fin 2) (Fin 2) T) =
      (toGL g : Matrix (Fin 2) (Fin 2) S).map f.hom := rfl

/-- The inverse matrix of `(GL₂ f) g` is `g⁻¹.map f`. -/
theorem gl2Functor_map_inv {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T) (g : gl2Functor.obj S) :
    Units.val ((toGL ((gl2Functor.map f).hom g))⁻¹) =
      (Units.val ((toGL g)⁻¹)).map f.hom := rfl

/-- Faithfully flat descent of elements: `S → T ⇉ T ⊗_S T` is an equaliser. -/
theorem exists_eq_of_faithfullyFlat {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T)
    (hf : (f.hom : S →+* T).FaithfullyFlat) (t : T)
    (ht : ∀ (T' : CommAlgCat.{0} ℚ) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ → g₁.hom t = g₂.hom t) :
    ∃ s, f.hom s = t := by
  let _ : Algebra S T := (f.hom : S →+* T).toAlgebra
  have : Module.FaithfullyFlat S T := hf
  have : IsScalarTower ℚ S T := IsScalarTower.of_algebraMap_eq fun r => (f.hom.commutes r).symm
  let gl : T →ₐ[ℚ] TensorProduct S T T :=
    (Algebra.TensorProduct.includeLeft : T →ₐ[S] TensorProduct S T T).restrictScalars ℚ
  let gr : T →ₐ[ℚ] TensorProduct S T T :=
    (Algebra.TensorProduct.includeRight : T →ₐ[S] TensorProduct S T T).restrictScalars ℚ
  have key := ht (CommAlgCat.of ℚ (TensorProduct S T T)) (CommAlgCat.ofHom gl)
    (CommAlgCat.ofHom gr) (CommAlgCat.hom_ext (AlgHom.ext fun s => by
      change TensorProduct.tmul S (f.hom s) (1 : T) = TensorProduct.tmul S (1 : T) (f.hom s)
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := S) s).trans rfl))
  obtain ⟨s, hs⟩ := ((Algebra.IsEffective.of_faithfullyFlat S T) t).1
    ((Algebra.TensorProduct.includeLeftSubRight_apply (R := S) t).trans (sub_eq_zero.2 key))
  exact ⟨s, hs⟩

/-- Faithfully flat descent of `2 × 2` matrices. -/
theorem exists_matrix_eq_of_faithfullyFlat {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T)
    (hf : (f.hom : S →+* T).FaithfullyFlat) (m : Matrix (Fin 2) (Fin 2) T)
    (hm : ∀ (T' : CommAlgCat.{0} ℚ) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ →
      m.map g₁.hom = m.map g₂.hom) :
    ∃ M : Matrix (Fin 2) (Fin 2) S, M.map f.hom = m := by
  have h : ∀ i j, ∃ s, f.hom s = m i j := fun i j => exists_eq_of_faithfullyFlat f hf _
    fun T' g₁ g₂ e => congrFun (congrFun (hm T' g₁ g₂ e) i) j
  choose M hM using h
  exact ⟨Matrix.of M, Matrix.ext hM⟩

/-- `M ↦ M.map f` is injective for `f` faithfully flat. -/
theorem map_injective_of_faithfullyFlat {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T)
    (hf : (f.hom : S →+* T).FaithfullyFlat) :
    Injective fun M : Matrix (Fin 2) (Fin 2) S => M.map f.hom := fun _ _ h =>
  Matrix.ext fun i j => hf.injective (congrFun (congrFun h i) j)

/-- `GL₂` is an fpqc sheaf: faithfully flat descent (the equaliser property). -/
theorem gl2_descent {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T)
    (hf : (f.hom : S →+* T).FaithfullyFlat) (g : gl2Functor.obj T)
    (hc : ∀ (T' : CommAlgCat.{0} ℚ) (g₁ g₂ : T ⟶ T'), f ≫ g₁ = f ≫ g₂ →
      (gl2Functor.map g₁).hom g = (gl2Functor.map g₂).hom g) :
    ∃! g₀ : gl2Functor.obj S, (gl2Functor.map f).hom g₀ = g := by
  have hinj := map_injective_of_faithfullyFlat f hf
  obtain ⟨M, hM⟩ := exists_matrix_eq_of_faithfullyFlat f hf
    (toGL g : Matrix (Fin 2) (Fin 2) T)
    fun T' g₁ g₂ e => congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) T' =>
      (u : Matrix (Fin 2) (Fin 2) T')) (hc T' g₁ g₂ e)
  obtain ⟨N, hN⟩ := exists_matrix_eq_of_faithfullyFlat f hf
    (Units.val ((toGL g)⁻¹))
    fun T' g₁ g₂ e => congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) T' =>
      ((u⁻¹ : Matrix.GeneralLinearGroup (Fin 2) T') : Matrix (Fin 2) (Fin 2) T')) (hc T' g₁ g₂ e)
  have hMN : M * N = 1 := hinj (by
    simp only [Matrix.map_mul, hM, hN, Matrix.map_one, map_zero, map_one]
    exact (toGL g).mul_inv)
  have hNM : N * M = 1 := hinj (by
    simp only [Matrix.map_mul, hM, hN, Matrix.map_one, map_zero, map_one]
    exact (toGL g).inv_mul)
  refine ⟨(⟨M, N, hMN, hNM⟩ : Matrix.GeneralLinearGroup (Fin 2) S), Units.ext hM, ?_⟩
  intro g' hg'
  refine Units.ext (hinj ?_)
  exact (congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) T =>
    (u : Matrix (Fin 2) (Fin 2) T)) hg').trans hM.symm

/-- `GL₂(0)` is trivial. -/
theorem gl2_subsingleton (S : CommAlgCat.{0} ℚ) [Subsingleton S] :
    Subsingleton (gl2Functor.obj S) :=
  ⟨fun _ _ => Units.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _)⟩

/-- `GL₂(S₁ × S₂) = GL₂(S₁) × GL₂(S₂)`. -/
theorem gl2_prod (S₁ S₂ : CommAlgCat.{0} ℚ) (a : gl2Functor.obj S₁) (b : gl2Functor.obj S₂) :
    ∃! c : gl2Functor.obj (CommAlgCat.of ℚ (S₁ × S₂)),
      (gl2Functor.map (CommAlgCat.ofHom (AlgHom.fst ℚ S₁ S₂))).hom c = a ∧
      (gl2Functor.map (CommAlgCat.ofHom (AlgHom.snd ℚ S₁ S₂))).hom c = b := by
  let a' : Matrix.GeneralLinearGroup (Fin 2) S₁ := a
  let b' : Matrix.GeneralLinearGroup (Fin 2) S₂ := b
  have hj : ∀ M N : Matrix (Fin 2) (Fin 2) (S₁ × S₂), M.map Prod.fst = N.map Prod.fst →
      M.map Prod.snd = N.map Prod.snd → M = N := fun _ _ h₁ h₂ =>
    Matrix.ext fun i j => Prod.ext (congrFun (congrFun h₁ i) j) (congrFun (congrFun h₂ i) j)
  let v : Matrix (Fin 2) (Fin 2) (S₁ × S₂) := Matrix.of fun i j => ((a' : Matrix _ _ S₁) i j,
    (b' : Matrix _ _ S₂) i j)
  let w : Matrix (Fin 2) (Fin 2) (S₁ × S₂) := Matrix.of fun i j =>
    (((a'⁻¹ : Matrix.GeneralLinearGroup (Fin 2) S₁) : Matrix _ _ S₁) i j,
      ((b'⁻¹ : Matrix.GeneralLinearGroup (Fin 2) S₂) : Matrix _ _ S₂) i j)
  have hfst : ∀ M N : Matrix (Fin 2) (Fin 2) (S₁ × S₂),
      (M * N).map Prod.fst = M.map Prod.fst * N.map Prod.fst :=
    fun _ _ => Matrix.map_mul (f := RingHom.fst S₁ S₂)
  have hsnd : ∀ M N : Matrix (Fin 2) (Fin 2) (S₁ × S₂),
      (M * N).map Prod.snd = M.map Prod.snd * N.map Prod.snd :=
    fun _ _ => Matrix.map_mul (f := RingHom.snd S₁ S₂)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (S₁ × S₂)).map Prod.fst = 1 :=
    Matrix.map_one _ rfl rfl
  have h2 : (1 : Matrix (Fin 2) (Fin 2) (S₁ × S₂)).map Prod.snd = 1 :=
    Matrix.map_one _ rfl rfl
  have hvw : v * w = 1 := hj _ _ (by rw [hfst, h1]; exact a'.mul_inv)
    (by rw [hsnd, h2]; exact b'.mul_inv)
  have hwv : w * v = 1 := hj _ _ (by rw [hfst, h1]; exact a'.inv_mul)
    (by rw [hsnd, h2]; exact b'.inv_mul)
  refine ⟨(⟨v, w, hvw, hwv⟩ : Matrix.GeneralLinearGroup (Fin 2) (S₁ × S₂)),
    ⟨Units.ext rfl, Units.ext rfl⟩, ?_⟩
  rintro c ⟨hc₁, hc₂⟩
  exact Units.ext (hj _ _ (congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) S₁ =>
    (u : Matrix (Fin 2) (Fin 2) S₁)) hc₁)
    (congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) S₂ =>
    (u : Matrix (Fin 2) (Fin 2) S₂)) hc₂))

/-- The trivial `GL₂`-torsor `GL₂ × Y → Y` over a prestack `Y` (left multiplication);
over a de Rham prestack it is the trivial local system (trivial bundle, connection `d`). -/
def gl2TrivialTorsor (Y : CommAlgCat.{0} ℚ ⥤ Type) : PrestackTorsor gl2Functor Y where
  total :=
    { obj S := gl2Functor.obj S × Y.obj S
      map f := TypeCat.ofHom fun p => ((gl2Functor.map f).hom p.1, Y.map f p.2)
      map_id _ := by ext q <;> simp only [Functor.map_id_apply] <;> rfl
      map_comp _ _ := by ext q <;> simp only [Functor.map_comp] <;> rfl }
  proj := { app S := TypeCat.ofHom fun p => p.2, naturality _ _ _ := rfl }
  act S g p := (g * p.1, p.2)
  act_one S p := Prod.ext (one_mul p.1) rfl
  act_mul S g h p := Prod.ext (mul_assoc g h p.1) rfl
  map_act f g p := Prod.ext (map_mul (gl2Functor.map f).hom g p.1) rfl
  proj_act _ _ _ := rfl
  existsUnique_act S p p' h := by
    have h' : p.2 = p'.2 := h
    refine ⟨p'.1 * p.1⁻¹, Prod.ext (inv_mul_cancel_right p'.1 p.1) h', fun g hg => ?_⟩
    have hg1 : g * p.1 = p'.1 := congrArg Prod.fst hg
    exact eq_mul_inv_of_mul_eq hg1
  locallyTrivial S y := ⟨S, 𝟙 S, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    (1, Y.map (𝟙 S) y), rfl⟩
  descent {S T} f hf y p hp hc := by
    obtain ⟨g₀, hg₀, hu⟩ := gl2_descent f hf p.1 fun T' g₁ g₂ e =>
      congrArg Prod.fst (hc T' g₁ g₂ e)
    refine ⟨(g₀, y), ⟨rfl, Prod.ext hg₀ hp.symm⟩, fun q ⟨hq, hfq⟩ => Prod.ext ?_ hq⟩
    exact hu q.1 (congrArg Prod.fst hfq)
  descent_zero S _ y := by
    have := gl2_subsingleton S
    exact ⟨(1, y), rfl, fun q hq => Prod.ext (Subsingleton.elim _ _) hq⟩
  descent_prod S₁ S₂ y p₁ p₂ h₁ h₂ := by
    obtain ⟨c, ⟨hc₁, hc₂⟩, hu⟩ := gl2_prod S₁ S₂ p₁.1 p₂.1
    refine ⟨(c, y), ⟨rfl, Prod.ext hc₁ h₁.symm, Prod.ext hc₂ h₂.symm⟩, ?_⟩
    rintro q ⟨hq, hq₁, hq₂⟩
    exact Prod.ext (hu q.1 ⟨congrArg Prod.fst hq₁, congrArg Prod.fst hq₂⟩) hq

/-- A product of matrices with vanishing `(i, j)` entry (`i ≠ j`) has one too. -/
theorem mul_apply_offDiag_eq_zero {S : Type} [CommRing S] {i j : Fin 2} (hij : i ≠ j)
    {a b : Matrix (Fin 2) (Fin 2) S} (ha : a i j = 0) (hb : b i j = 0) : (a * b) i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_apply, Fin.sum_univ_two]

/-- The triangular subgroup `{g ∈ GL₂(S) | g_{ij} = 0}` (`i ≠ j`); the condition on
`g⁻¹` is automatic and recorded for closure under inverses. `(i, j) = (1, 0)`: the upper
triangular Borel `B`; `(0, 1)`: the opposite Borel `B⁻`. -/
def triangular (i j : Fin 2) (hij : i ≠ j) (S : CommAlgCat.{0} ℚ) :
    Subgroup (gl2Functor.obj S) where
  carrier := {g | (toGL g : Matrix (Fin 2) (Fin 2) S) i j = 0 ∧
    (Units.val ((toGL g)⁻¹)) i j = 0}
  mul_mem' {a b} ha hb := ⟨mul_apply_offDiag_eq_zero hij ha.1 hb.1, by
    change (Units.val ((toGL b)⁻¹) * Units.val ((toGL a)⁻¹)) i j = 0
    exact mul_apply_offDiag_eq_zero hij hb.2 ha.2⟩
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) S) i j = 0 ∧ (1 : Matrix (Fin 2) (Fin 2) S) i j = 0
    simp [Matrix.one_apply_ne hij]
  inv_mem' {g} hg := ⟨hg.2, by
    change (toGL g : Matrix (Fin 2) (Fin 2) S) i j = 0
    exact hg.1⟩

/-- `B(S) ⊆ GL₂(S)`, the upper triangular Borel subgroup. -/
abbrev upperBorel : ∀ S, Subgroup (gl2Functor.obj S) := triangular 1 0 (by decide)

/-- `B⁻(S) ⊆ GL₂(S)`, the opposite (lower triangular) Borel subgroup, `P̌⁻ = B̌⁻` for `GL₂`. -/
abbrev lowerBorel : ∀ S, Subgroup (gl2Functor.obj S) := triangular 0 1 (by decide)

/-- The triangular subgroups are stable under base change. -/
theorem triangular_map (i j : Fin 2) (hij : i ≠ j) {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T)
    (g : gl2Functor.obj S) (hg : g ∈ triangular i j hij S) :
    (gl2Functor.map f).hom g ∈ triangular i j hij T := by
  refine ⟨?_, ?_⟩
  · rw [gl2Functor_map_val, Matrix.map_apply, hg.1, map_zero]
  · rw [gl2Functor_map_inv, Matrix.map_apply, hg.2, map_zero]

/-- The triangular subgroups descend along faithfully flat maps. -/
theorem mem_triangular_of_map (i j : Fin 2) (hij : i ≠ j) {S T : CommAlgCat.{0} ℚ}
    (f : S ⟶ T) (hf : (f.hom : S →+* T).FaithfullyFlat) (g : gl2Functor.obj S)
    (hg : (gl2Functor.map f).hom g ∈ triangular i j hij T) : g ∈ triangular i j hij S := by
  refine ⟨hf.injective ?_, hf.injective ?_⟩
  · rw [map_zero]
    exact (Matrix.map_apply (M := (toGL g : Matrix (Fin 2) (Fin 2) S))).symm.trans hg.1
  · rw [map_zero]
    exact (Matrix.map_apply (M := Units.val ((toGL g)⁻¹))).symm.trans hg.2

/-- The reduction `K × Y ⊆ GL₂ × Y` of the trivial torsor to a subgroup `K` stable under
base change and descending along faithfully flat maps. -/
def trivialReduction (Y : CommAlgCat.{0} ℚ ⥤ Type) (K : ∀ S, Subgroup (gl2Functor.obj S))
    (hK : ∀ {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T) (g), g ∈ K S → (gl2Functor.map f).hom g ∈ K T)
    (hK' : ∀ {S T : CommAlgCat.{0} ℚ} (f : S ⟶ T), (f.hom : S →+* T).FaithfullyFlat →
      ∀ g, (gl2Functor.map f).hom g ∈ K T → g ∈ K S) :
    (gl2TrivialTorsor Y).Reduction K where
  carrier S := {p | p.1 ∈ K S}
  map_mem f p hp := hK f p.1 hp
  act_mem S _ _ hg hp := (K S).mul_mem hg hp
  transitive S p p' hp hp' h := ⟨p'.1 * p.1⁻¹, (K S).mul_mem hp' ((K S).inv_mem hp),
    Prod.ext (inv_mul_cancel_right p'.1 p.1) h⟩
  locallyMeets S y := ⟨S, 𝟙 S, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    (1, Y.map (𝟙 S) y), (K S).one_mem, rfl⟩
  mem_of_map_mem f hf p hp := hK' f hf p.1 hp

/-- The affine line `X = 𝔸¹_ℚ = Spec ℚ[x]` as a prestack. -/
abbrev affineLine : CommAlgCat.{0} ℚ ⥤ Type :=
  coyoneda.obj (Opposite.op (CommAlgCat.of ℚ ℚ[X]))

/-- `U = 𝔸¹ - 0 = 𝔾_m = Spec ℚ[x, x⁻¹]` as a prestack. -/
abbrev puncturedLine : CommAlgCat.{0} ℚ ⥤ Type :=
  coyoneda.obj (Opposite.op (CommAlgCat.of ℚ (LaurentPolynomial ℚ)))

/-- The open embedding `j : 𝔸¹ - 0 → 𝔸¹`, dual to `ℚ[x] → ℚ[x, x⁻¹]`. -/
def puncturedInclusion : puncturedLine ⟶ affineLine :=
  coyoneda.map (CommAlgCat.ofHom (Polynomial.toLaurentAlg (R := ℚ))).op

/-- The test ring `R = ℚ`. -/
abbrev baseRing : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ

/-- The trivial `GL₂`-local system `(𝒪², d)` on `𝔸¹_ℚ` (relative to `R = ℚ`): the
trivial `GL₂`-torsor over `(𝔸¹ × Spec ℚ)_dR`. -/
def trivialGL2LocalSystem : DeRhamLocalSystem gl2Functor affineLine baseRing :=
  gl2TrivialTorsor _

/-- The horizontal reduction of the trivial `GL₂`-local system on `𝔸¹_ℚ` to the opposite Borel
`B⁻` (lower triangular): the flag `0 ⊂ 𝒪 e₂ ⊂ 𝒪²`, preserved by `d`. -/
def lowerBorelReduction : trivialGL2LocalSystem.Reduction lowerBorel :=
  trivialReduction _ lowerBorel (triangular_map 0 1 (by decide))
    (mem_triangular_of_map 0 1 (by decide))

/-- A point of `BorelParabolicBundle` for `Ǧ = GL₂`, `P̌⁻ = B̌⁻` on `X = 𝔸¹_ℚ`, `U = 𝔾_m`,
`R = ℚ`: the trivial bundle `𝒪²`, its standard `B`-reduction on `U` and its `B⁻`-reduction
on `X`. -/
def gl2BorelParabolic :
    BorelParabolicBundle puncturedInclusion baseRing upperBorel lowerBorel where
  bundle := trivialGL2LocalSystem.toBundle
  borel := ((trivialReduction _ upperBorel (triangular_map 1 0 (by decide))
    (mem_triangular_of_map 1 0 (by decide))).pullback
    (toDeRham affineLine baseRing)).pullback (relativePrestackMapLeft puncturedInclusion baseRing)
  parabolic := lowerBorelReduction.pullback (toDeRham affineLine baseRing)

/-- The Borel and its opposite are proper: the Weyl element `w = [[0, 1], [1, 0]]` lies in
neither `B(ℚ)` nor `B⁻(ℚ)`. -/
theorem weyl_not_mem_borels :
    ∃ w : gl2Functor.obj baseRing, w ∉ upperBorel baseRing ∧ w ∉ lowerBorel baseRing := by
  let w : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two],
      by simp [Matrix.one_fin_two]⟩
  exact ⟨w, fun h => by simpa [w] using h.1, fun h => by simpa [w] using h.1⟩

end OperNilpSanity

end OperNilpotentTests
