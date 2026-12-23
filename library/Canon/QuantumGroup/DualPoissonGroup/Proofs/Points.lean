/-
The points of the dual Poisson group as the characters of its regular functions.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The dual Poisson group as an affine variety

The regular functions on `G*` are the functions on the set `G*` that the matrix coefficients of
its two factors generate.  For a Cartan datum of finite type `G*` is the affine variety with this
coordinate ring: its points are the homomorphisms of the ring to `ℂ`, and it is closed in the
pairs of linear maps of `𝔤`.  So an isomorphism of the ring with an algebra `Z` is an isomorphism
of `Spec Z` with `G*`, in particular for the `l`-centre `Z₀` of the specialised De Concini–Kac
form.

## Main results

* `QuantumGroup.CartanDatum.existsUnique_dualGroup_point`: the points of `G*`.
* `QuantumGroup.CartanDatum.existsUnique_equiv_dualGroup`: isomorphisms of algebras as
  isomorphisms of varieties.
* `QuantumGroup.CartanDatum.mem_dualGroup_of_forall_aeval`: `G*` is closed.
* `QuantumGroup.Uq.exists_equiv_lCenter_points`: the isomorphism of `Spec Z₀` with `G*`.
-/

noncomputable section

open MvPolynomial DerivationPairing InfinitesimalTranslation

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] (C : CartanDatum I) [Fintype I] (hC : C.IsFiniteType)

section Coordinates

variable {τ σ : Type*} [Fintype τ] [Fintype σ] {k : τ → ℕ} {h : σ → ℕ}
  {bm : Module.Basis τ ℂ (CartanMatrix.negNilradical C.cartan)}
  {bp : Module.Basis σ ℂ (CartanMatrix.posNilradical C.cartan)}
  (ρm : CartanMatrix.negNilradical C.cartan →ₗ⁅ℂ⁆
    Derivation ℂ (MvPolynomial τ ℂ) (MvPolynomial τ ℂ))
  (ρp : CartanMatrix.posNilradical C.cartan →ₗ⁅ℂ⁆
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
  [DecidableEq τ] [DecidableEq σ]
  (hkdeg : ∀ i j, ∀ a ∈ (ρm (bm i) (X j)).support, Finsupp.weight k a + k i ≤ k j)
  (hkpos : ∀ i, 0 < k i)
  (hkδ : ∀ i j, constantCoeff (ρm (bm i) (X j)) = if i = j then 1 else 0)
  (hdeg : ∀ i j, ∀ a ∈ (ρp (bp i) (X j)).support, Finsupp.weight h a + h i ≤ h j)
  (hpos : ∀ i, 0 < h i)
  (hδ : ∀ i j, constantCoeff (ρp (bp i) (X j)) = if i = j then 1 else 0)

include hkdeg hkpos hkδ hdeg hpos hδ

omit [Fintype I] in
/-- A homomorphism of the Laurent polynomials to `ℂ` is the evaluation at some parameters. -/
theorem exists_laurentEval_eq
    (χ : AddMonoidAlgebra ℂ ((τ → ℕ) × (I →₀ ℤ) × (σ → ℕ)) →ₐ[ℂ] ℂ) :
    ∃ p, ∀ f, χ f = C.laurentEval k h ρm ρp f p := by
  obtain ⟨Y, hY⟩ := (bijective_expEval hkdeg hkpos hkδ).2 (χ.comp (inclNeg I τ σ))
  obtain ⟨Z, hZ⟩ := (bijective_expEval hdeg hpos hδ).2 (χ.comp (inclPos I τ σ))
  let ψ : Multiplicative (I →₀ ℤ) →* ℂ :=
    { toFun := fun μ => χ (AddMonoidAlgebra.single (0, μ.toAdd, 0) 1)
      map_one' := map_one χ
      map_mul' := fun μ ν => by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single]
        simp }
  let c : I → ℂˣ := fun i => ψ.toHomUnits (.ofAdd (Finsupp.single i 1))
  have hc : ∀ μ : I →₀ ℤ, torusCharacter c μ = ψ.toHomUnits (.ofAdd μ) := fun μ => by
    induction μ using Finsupp.induction_linear with
    | zero => rw [torusCharacter_zero, ofAdd_zero, map_one]
    | add μ ν hμ hν => rw [torusCharacter_add, hμ, hν, ofAdd_add, map_mul]
    | single i n =>
      rw [torusCharacter, Finsupp.prod_single_index (zpow_zero _), ← map_zpow, ← ofAdd_zsmul,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨(Y, c, Z), fun f => ?_⟩
  have hT := single_mem_of_generators (T := AlgHom.equalizer χ
    ((Pi.evalAlgHom ℂ _ (Y, c, Z)).comp (C.laurentEval k h ρm ρp))) (fun μ => ?_) (fun f => ?_)
    fun f => ?_
  · have : f ∈ AlgHom.equalizer χ
      ((Pi.evalAlgHom ℂ _ (Y, c, Z)).comp (C.laurentEval k h ρm ρp)) := hT ▸ Algebra.mem_top
    exact this
  · rw [AlgHom.mem_equalizer, AlgHom.comp_apply, Pi.evalAlgHom_apply, laurentEval_single C ρm ρp]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, mul_one, hc]
    rfl
  · rw [AlgHom.mem_equalizer, AlgHom.comp_apply, Pi.evalAlgHom_apply, laurentEval_inclNeg C ρm ρp,
      hY]
    rfl
  · rw [AlgHom.mem_equalizer, AlgHom.comp_apply, Pi.evalAlgHom_apply, laurentEval_inclPos C ρm ρp,
      hZ]
    rfl

include hC in
/-- A homomorphism of the regular functions to `ℂ` is the evaluation at a point, given
coordinates. -/
theorem exists_point_of_coordinates (χ : CartanMatrix.dualGroupFunctions C.cartan →ₐ[ℂ] ℂ) :
    ∃ p : CartanMatrix.dualGroup C.cartan,
      ∀ f, χ f = (f : CartanMatrix.dualGroup C.cartan → ℂ) p := by
  set e := C.functionsEquiv hC ρm ρp hkdeg hkpos hkδ hdeg hpos hδ
  obtain ⟨p, hp⟩ := C.exists_laurentEval_eq ρm ρp hkdeg hkpos hkδ hdeg hpos hδ
    (χ.comp e.symm.toAlgHom)
  refine ⟨C.dualGroupPoint hC p, fun f => ?_⟩
  obtain ⟨g, rfl⟩ := e.symm.surjective f
  exact (hp g).trans (C.laurentFunctions_apply_point hC ρm ρp g p).symm

end Coordinates

include hC

/-- **The points of `G*` are the homomorphisms of its regular functions to `ℂ`.** -/
theorem existsUnique_dualGroup_point
    (χ : CartanMatrix.dualGroupFunctions C.cartan →ₐ[ℂ] ℂ) :
    ∃! p : CartanMatrix.dualGroup C.cartan,
      ∀ f, χ f = (f : CartanMatrix.dualGroup C.cartan → ℂ) p := by
  refine existsUnique_of_exists_of_unique ?_ fun p q hp hq => ?_
  · obtain ⟨w, hw⟩ := hC.exists_isLongestWord
    obtain ⟨l, hl, hprime⟩ := Nat.exists_infinite_primes (3 + ∑ i, C.d i)
    have hl2 : 2 < l := by omega
    have hd : ∀ i, l.Coprime (C.d i) := fun i =>
      Nat.coprime_of_lt_prime (C.d_pos i).ne' (by
        have := Finset.single_le_sum (f := C.d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega) hprime
    have hζ := Complex.isPrimitiveRoot_exp l hprime.ne_zero
    lift Complex.exp (2 * Real.pi * Complex.I / l) to ℂˣ using hζ.isUnit hprime.ne_zero with ζ
    have hodd := hprime.odd_of_ne_two hl2.ne'
    have hl1 := hprime.one_lt
    have h1 := Uq.contractRight_aug_lCenterComul hC hl1 hodd hd hζ hw
    have h2 := Uq.contractLeft_aug_lCenterComul hC hl1 hodd hd hζ hw
    have h3 := Uq.lCenterComul_bracket hC hl1 hodd hd hζ hw
    have h4 := fun i r (hr : C.wordRoot w r = Finsupp.single i 1) =>
      Uq.lCenterComul_simple_pos hC hl1 hodd hd hζ hw hr
    have h5 := fun i r (hr : C.wordRoot w r = Finsupp.single i 1) =>
      Uq.lCenterComul_simple_neg hC hl1 hodd hd hζ hw hr
    have h6 := Uq.lCenterComul_assoc hC hl1 hodd hd hζ hw
    obtain ⟨bp, hbp⟩ := Uq.exists_posBasis hC hl1 hodd hd hζ hw
    obtain ⟨bm, hbm⟩ := Uq.exists_negBasis hC hl1 hodd hd hζ hw
    obtain ⟨ρp, -, hdeg, hδ⟩ := Uq.exists_posDerivations h1
      (Uq.lCenterComul_torus hC hl1 hodd hd hζ hw)
      (Uq.lCenterComul_negMonomial_mem hC hl1 hodd hd hζ hw) h2 h3 h4 h5 h6 hbp
    obtain ⟨ρm, -, hkdeg, hkδ⟩ := Uq.exists_negDerivations h1
      (Uq.lCenterComul_posMonomial_mem hC hl1 hodd hd hζ hw) h2 h3 h4 h5 h6 hbm
    exact C.exists_point_of_coordinates hC ρm ρp hkdeg (Uq.rootHeight_pos (hw := hw)) hkδ hdeg
      (Uq.rootHeight_pos (hw := hw)) hδ χ
  · have h : ∀ s, CartanMatrix.dualGroupComponent C.cartan p s =
        CartanMatrix.dualGroupComponent C.cartan q s := fun s => LinearMap.ext fun x =>
      Module.eval_apply_injective ℂ <| LinearMap.ext fun φ =>
        (hp ⟨_, CartanMatrix.dualGroupCoefficient_mem C.cartan s φ x⟩).symm.trans (hq _)
    exact Subtype.ext (Prod.ext (h 0) (h 1))

/-- An isomorphism `e` of the regular functions of `G*` with an algebra `Z` is an isomorphism of
the variety `Spec Z` with `G*`: the points of `Spec Z`, the homomorphisms of `Z` to `ℂ`, correspond
to the points of `G*` in exactly one way for which `f` and `e f` have the same values. -/
theorem existsUnique_equiv_dualGroup {Z : Type*} [Semiring Z] [Algebra ℂ Z]
    (e : CartanMatrix.dualGroupFunctions C.cartan ≃ₐ[ℂ] Z) :
    ∃! Φ : (Z →ₐ[ℂ] ℂ) ≃ CartanMatrix.dualGroup C.cartan,
      ∀ (χ : Z →ₐ[ℂ] ℂ) (f : CartanMatrix.dualGroupFunctions C.cartan),
        χ (e f) = f.1 (Φ χ) := by
  choose Φ hΦ hΦ' using fun χ : Z →ₐ[ℂ] ℂ => C.existsUnique_dualGroup_point hC (χ.comp e.toAlgHom)
  have hbij : Function.Bijective Φ := by
    refine ⟨fun χ χ' h => AlgHom.ext fun z => ?_, fun p => ?_⟩
    · obtain ⟨f, rfl⟩ := e.surjective z
      exact (hΦ χ f).trans (h ▸ (hΦ χ' f).symm)
    · let χ : Z →ₐ[ℂ] ℂ := ((Pi.evalAlgHom ℂ _ p).comp
        (CartanMatrix.dualGroupFunctions C.cartan).val).comp e.symm.toAlgHom
      exact ⟨χ, (hΦ' χ p fun f => congrArg
        (fun g : CartanMatrix.dualGroupFunctions C.cartan => g.1 p) (e.symm_apply_apply f)).symm⟩
  exact ⟨.ofBijective Φ hbij, hΦ, fun Ψ hΨ => Equiv.ext fun χ => hΦ' χ _ fun f => hΨ χ f⟩

/-- `G*` is Zariski closed in the pairs of linear maps of `𝔤`: a pair lies in it if its matrix
coefficients satisfy every polynomial equation that those of the points of `G*` satisfy. -/
theorem mem_dualGroup_of_forall_aeval
    {p : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) ×
      Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hp : ∀ P : MvPolynomial (Fin 2 × Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan) ×
        Matrix.ToLieAlgebra ℂ C.cartan) ℂ,
      (∀ q ∈ CartanMatrix.dualGroup C.cartan,
        aeval (fun t => t.2.1 ((if t.1 = 0 then q.1 else q.2) t.2.2)) P = 0) →
      aeval (fun t => t.2.1 ((if t.1 = 0 then p.1 else p.2) t.2.2)) P = 0) :
    p ∈ CartanMatrix.dualGroup C.cartan := by
  set F : MvPolynomial (Fin 2 × Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan) ×
      Matrix.ToLieAlgebra ℂ C.cartan) ℂ →ₐ[ℂ] CartanMatrix.dualGroupFunctions C.cartan :=
    aeval fun t => ⟨_, CartanMatrix.dualGroupCoefficient_mem C.cartan t.1 t.2.1 t.2.2⟩ with hF
  have hval : ∀ P (q : CartanMatrix.dualGroup C.cartan), (F P).1 q =
      aeval (fun t => t.2.1 ((if t.1 = 0 then q.1.1 else q.1.2) t.2.2)) P := fun P q =>
    DFunLike.congr_fun (f := ((Pi.evalAlgHom ℂ _ q).comp
      (CartanMatrix.dualGroupFunctions C.cartan).val).comp F) (algHom_ext fun t => by
        simp [hF, CartanMatrix.dualGroupCoefficient, CartanMatrix.dualGroupComponent]) P
  have hsurj : Function.Surjective F := fun f => by
    have hle : CartanMatrix.dualGroupFunctions C.cartan ≤
        ((CartanMatrix.dualGroupFunctions C.cartan).val.comp F).range := Algebra.adjoin_le <| by
      rintro _ ⟨s, φ, x, rfl⟩
      exact ⟨X (s, φ, x), by simp [hF]⟩
    obtain ⟨P, hP⟩ := hle f.2
    exact ⟨P, Subtype.ext hP⟩
  have hker : RingHom.ker F.toRingHom ≤ RingHom.ker (aeval (R := ℂ) fun t : Fin 2 ×
      Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan) × Matrix.ToLieAlgebra ℂ C.cartan =>
        t.2.1 ((if t.1 = 0 then p.1 else p.2) t.2.2)).toRingHom := fun P hP =>
    hp P fun q hq => (hval P ⟨q, hq⟩).symm.trans (congrArg (fun f => f.1 ⟨q, hq⟩) hP)
  obtain ⟨q, hq, -⟩ := C.existsUnique_dualGroup_point hC (AlgHom.liftOfSurjective F hsurj _ hker)
  have h : ∀ s : Fin 2, (if s = 0 then p.1 else p.2) = if s = 0 then q.1.1 else q.1.2 :=
    fun s => LinearMap.ext fun x => Module.eval_apply_injective ℂ <| LinearMap.ext fun φ => by
      simpa [hval] using hq (F (X (s, φ, x)))
  exact (Prod.ext (h 0) (h 1) : p = q.1) ▸ q.2

end QuantumGroup.CartanDatum

/-- **The isomorphism of `Spec Z₀` with `G*`.**  For a simple Lie algebra and a primitive `l`-th
root of unity, `l` odd and prime to the `d_i`: the points of the spectrum of the `l`-centre
correspond to the points of `G*`; the functions of `Z₀` on the spectrum become the regular functions
on `G*`, and the bracket of `Z₀` a multiple, by a constant other than zero, of a standard Poisson
structure. -/
theorem QuantumGroup.Uq.exists_equiv_lCenter_points {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (l : ℕ) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (ε : ℂˣ) (hε : IsPrimitiveRoot (ε : ℂ) l) (w : List I)
    (hw : C.IsLongestWord w) :
    ∃ (Φ : (deConciniKacSpecialization.lCenter ℂ C ε w l →ₐ[ℂ] ℂ) ≃
        CartanMatrix.dualGroup C.cartan)
      (e : CartanMatrix.dualGroupFunctions C.cartan ≃ₐ[ℂ]
        deConciniKacSpecialization.lCenter ℂ C ε w l)
      (Q : PoissonAlgebra ℂ (CartanMatrix.dualGroupFunctions C.cartan)) (t : ℂ),
      (∀ (χ : deConciniKacSpecialization.lCenter ℂ C ε w l →ₐ[ℂ] ℂ)
          (f : CartanMatrix.dualGroupFunctions C.cartan), χ (e f) = f.1 (Φ χ)) ∧ t ≠ 0 ∧
        (∃ c, CartanMatrix.IsStandardDualPoisson C hC.1 c Q) ∧
        ∀ f g, deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice C) ε
          (e f : deConciniKacSpecialization ℂ C ε) (e g : deConciniKacSpecialization ℂ C ε)
          (t • (e (Q.bracket f g) : deConciniKacSpecialization ℂ C ε)) := by
  obtain ⟨-, -, -, e, Q, t, h⟩ := deConciniKacLCenter_spectrum_proved C hC l hl hodd hd ε hε w hw
  obtain ⟨Φ, hΦ, -⟩ := C.existsUnique_equiv_dualGroup hC.1 e
  exact ⟨Φ, e, Q, t, hΦ, h⟩

end
