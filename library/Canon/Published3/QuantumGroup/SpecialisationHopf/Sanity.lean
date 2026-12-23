import Canon.Published3.QuantumGroup.SpecialisationHopf
import Canon.QuantumGroup.DeConciniKacAlgebra
import Mathlib.Tactic

/-!
# Tests of the Hopf algebra structure of the specialised De Concini–Kac form

The coproduct, the counit and the antipode have the standard values on the generators, and no other
bialgebra structure has these values. The algebra presented at `ζ` maps to the specialisation by a
homomorphism of bialgebras. For quantum `sl₂` and `ζ ≠ 1` the coproduct is not cocommutative.
-/

namespace Published3.SpecialisationHopfSanity

open QuantumGroup QuantumGroup.Uq TensorProduct Coalgebra

open deConciniKacSpecialization (E F K)

attribute [local instance] deConciniKacHopfAlgebra

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

/-- The coproduct of the class of an element of the form comes from the generic quantum group. -/
theorem comul_mk {ι : Type*} (s : Finset ι)
    (u v : ι → deConciniKacForm k k (RootDatum.rootLattice C))
    (x : deConciniKacForm k k (RootDatum.rootLattice C))
    (h : comul (R := RatFunc k) x.1 = ∑ i ∈ s, (u i).1 ⊗ₜ (v i).1) :
    comul (R := k) (deConciniKacSpecialization.mk k C ζ x) =
      ∑ i ∈ s, deConciniKacSpecialization.mk k C ζ (u i) ⊗ₜ
        deConciniKacSpecialization.mk k C ζ (v i) := by
  let := fieldSpecializationAlgebra k k ζ
  have := isScalarTower (laurentSubalgebra k k) (genericParameter k) (RootDatum.rootLattice C)
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc k)
    (deConciniKacForm k k (RootDatum.rootLattice C))
  have e (y : deConciniKacForm k k (RootDatum.rootLattice C)) :
      DeConciniKac.baseChangeEquiv k C ζ (1 ⊗ₜ y) = deConciniKacSpecialization.mk k C ζ y :=
    DeConciniKac.toSpecialization_inclusion k C ζ y
  simp only [← e]
  exact comul_hopfAlgebraOfForm (K := RatFunc k) (deConciniKacForm k k (RootDatum.rootLattice C))
    (Checks.IntegralHopf.comul_mem_range _ k) (Checks.IntegralHopf.counit_mem_range _ k)
    (Checks.IntegralHopf.antipode_mem _ k) (DeConciniKac.baseChangeEquiv k C ζ) s u v h

/-- The counit of the class of an element of the form is the value at `ζ` of its counit. -/
theorem counit_mk (x : deConciniKacForm k k (RootDatum.rootLattice C)) (a : laurentSubalgebra k k)
    (h : counit (R := RatFunc k) x.1 = a) :
    counit (R := k) (deConciniKacSpecialization.mk k C ζ x) =
      deConciniKacSpecialization.evalAt k ζ a := by
  let := fieldSpecializationAlgebra k k ζ
  have := isScalarTower (laurentSubalgebra k k) (genericParameter k) (RootDatum.rootLattice C)
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc k)
    (deConciniKacForm k k (RootDatum.rootLattice C))
  have e (y : deConciniKacForm k k (RootDatum.rootLattice C)) :
      DeConciniKac.baseChangeEquiv k C ζ (1 ⊗ₜ y) = deConciniKacSpecialization.mk k C ζ y :=
    DeConciniKac.toSpecialization_inclusion k C ζ y
  simp only [← e]
  exact counit_hopfAlgebraOfForm (K := RatFunc k) (deConciniKacForm k k (RootDatum.rootLattice C))
    (Checks.IntegralHopf.comul_mem_range _ k) (Checks.IntegralHopf.counit_mem_range _ k)
    (Checks.IntegralHopf.antipode_mem _ k) (DeConciniKac.baseChangeEquiv k C ζ) h

/-- The antipode of the class of an element of the form is the class of its antipode. -/
theorem antipode_mk (x y : deConciniKacForm k k (RootDatum.rootLattice C))
    (h : HopfAlgebra.antipode (RatFunc k) x.1 = y.1) :
    HopfAlgebra.antipode k (deConciniKacSpecialization.mk k C ζ x) =
      deConciniKacSpecialization.mk k C ζ y := by
  let := fieldSpecializationAlgebra k k ζ
  have := isScalarTower (laurentSubalgebra k k) (genericParameter k) (RootDatum.rootLattice C)
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc k)
    (deConciniKacForm k k (RootDatum.rootLattice C))
  have e (y : deConciniKacForm k k (RootDatum.rootLattice C)) :
      DeConciniKac.baseChangeEquiv k C ζ (1 ⊗ₜ y) = deConciniKacSpecialization.mk k C ζ y :=
    DeConciniKac.toSpecialization_inclusion k C ζ y
  simp only [← e]
  exact antipode_hopfAlgebraOfForm (K := RatFunc k) (deConciniKacForm k k (RootDatum.rootLattice C))
    (Checks.IntegralHopf.comul_mem_range _ k) (Checks.IntegralHopf.counit_mem_range _ k)
    (Checks.IntegralHopf.antipode_mem _ k) (DeConciniKac.baseChangeEquiv k C ζ) h

/-- `Δ K_μ = K_μ ⊗ K_μ`. -/
theorem comul_K (μ : I →₀ ℤ) : comul (R := k) (K k C ζ μ) = K k C ζ μ ⊗ₜ K k C ζ μ := by
  let t : deConciniKacForm k k (RootDatum.rootLattice C) := ⟨_, Checks.IntegralHopf.K_mem _ k μ⟩
  have h := comul_mk k C ζ {()} (fun _ => t) (fun _ => t) t
    (by rw [Finset.sum_singleton]; exact Uq.comul_K μ)
  rwa [Finset.sum_singleton] at h

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem comul_E (i : I) : comul (R := k) (E k C ζ i) =
    E k C ζ i ⊗ₜ K k C ζ (Finsupp.single i 1) + 1 ⊗ₜ E k C ζ i := by
  let e : deConciniKacForm k k (RootDatum.rootLattice C) := ⟨_, Checks.IntegralHopf.E_mem _ k i⟩
  have h := comul_mk k C ζ Finset.univ ![e, 1] ![⟨_, Checks.IntegralHopf.K_mem _ k _⟩, e] e
    (by rw [Fin.sum_univ_two]; exact Uq.comul_E i)
  rw [Fin.sum_univ_two] at h
  exact h.trans (congrArg (fun z => _ + z ⊗ₜ _) (map_one (deConciniKacSpecialization.mk k C ζ)))

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem comul_F (i : I) : comul (R := k) (F k C ζ i) =
    F k C ζ i ⊗ₜ 1 + K k C ζ (-Finsupp.single i 1) ⊗ₜ F k C ζ i := by
  let f : deConciniKacForm k k (RootDatum.rootLattice C) := ⟨_, Checks.IntegralHopf.F_mem _ k i⟩
  have h := comul_mk k C ζ Finset.univ ![f, ⟨_, Checks.IntegralHopf.K_mem _ k _⟩] ![1, f] f
    (by rw [Fin.sum_univ_two]; exact Uq.comul_F i)
  rw [Fin.sum_univ_two] at h
  exact h.trans (congrArg (fun z => _ ⊗ₜ z + _) (map_one (deConciniKacSpecialization.mk k C ζ)))

/-- The counit of the generators. -/
theorem counit_generators :
    (∀ i, counit (R := k) (E k C ζ i) = 0) ∧ (∀ i, counit (R := k) (F k C ζ i) = 0) ∧
      ∀ μ, counit (R := k) (K k C ζ μ) = 1 := by
  refine ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · exact (counit_mk k C ζ ⟨_, Checks.IntegralHopf.E_mem _ k i⟩ 0 (Uq.counit_E i)).trans
      (map_zero _)
  · exact (counit_mk k C ζ ⟨_, Checks.IntegralHopf.F_mem _ k i⟩ 0 (Uq.counit_F i)).trans
      (map_zero _)
  · exact (counit_mk k C ζ ⟨_, Checks.IntegralHopf.K_mem _ k μ⟩ 1 (Uq.counit_K μ)).trans (map_one _)

/-- The antipode of the generators. -/
theorem antipode_generators :
    (∀ i, HopfAlgebra.antipode k (E k C ζ i) = -(E k C ζ i * K k C ζ (-Finsupp.single i 1))) ∧
      (∀ i, HopfAlgebra.antipode k (F k C ζ i) = -(K k C ζ (Finsupp.single i 1) * F k C ζ i)) ∧
      ∀ μ, HopfAlgebra.antipode k (K k C ζ μ) = K k C ζ (-μ) := by
  have hmk (x y : Uq.deConciniKacForm k k (RootDatum.rootLattice C)) :
      deConciniKacSpecialization.mk k C ζ (-(x * y) : Uq.deConciniKacForm k k _) =
        -(deConciniKacSpecialization.mk k C ζ x * deConciniKacSpecialization.mk k C ζ y) :=
    (map_neg (deConciniKacSpecialization.mk k C ζ) _).trans
      (congrArg Neg.neg (map_mul (deConciniKacSpecialization.mk k C ζ) _ _))
  refine ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · refine (antipode_mk k C ζ ⟨_, Checks.IntegralHopf.E_mem _ k i⟩
      (-(⟨_, Checks.IntegralHopf.E_mem _ k i⟩ * ⟨_, Checks.IntegralHopf.K_mem _ k _⟩)) ?_).trans
        (hmk _ _)
    change (Uq.antipode _ _ (RootDatum.rootLattice C) (Uq.E _ _ _ i)).unop = _
    rw [Uq.antipode_E]
    rfl
  · refine (antipode_mk k C ζ ⟨_, Checks.IntegralHopf.F_mem _ k i⟩
      (-(⟨_, Checks.IntegralHopf.K_mem _ k _⟩ * ⟨_, Checks.IntegralHopf.F_mem _ k i⟩)) ?_).trans
        (hmk _ _)
    change (Uq.antipode _ _ (RootDatum.rootLattice C) (Uq.F _ _ _ i)).unop = _
    rw [Uq.antipode_F]
    rfl
  · refine antipode_mk k C ζ ⟨_, Checks.IntegralHopf.K_mem _ k μ⟩
      ⟨_, Checks.IntegralHopf.K_mem _ k (-μ)⟩ ?_
    change (Uq.antipode _ _ (RootDatum.rootLattice C) (Uq.K _ _ _ μ)).unop = _
    rw [Uq.antipode_K]
    rfl

/-- The coproduct is determined by its values on the generators. -/
theorem comul_unique (Δ : deConciniKacSpecialization k C ζ →ₐ[k]
      deConciniKacSpecialization k C ζ ⊗[k] deConciniKacSpecialization k C ζ)
    (hE : ∀ i, Δ (E k C ζ i) = E k C ζ i ⊗ₜ K k C ζ (Finsupp.single i 1) + 1 ⊗ₜ E k C ζ i)
    (hF : ∀ i, Δ (F k C ζ i) = F k C ζ i ⊗ₜ 1 + K k C ζ (-Finsupp.single i 1) ⊗ₜ F k C ζ i)
    (hK : ∀ μ, Δ (K k C ζ μ) = K k C ζ μ ⊗ₜ K k C ζ μ) :
    Δ = Bialgebra.comulAlgHom k (deConciniKacSpecialization k C ζ) := by
  refine AlgHom.ext_of_adjoin_eq_top (deConciniKacSpecialization.adjoin_eq_top k C ζ) ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · exact (hE i).trans (comul_E k C ζ i).symm
  · exact (hF i).trans (comul_F k C ζ i).symm
  · exact (hK μ).trans (comul_K k C ζ μ).symm

/-- **The link with the algebra presented at `ζ`.** A homomorphism of the De Concini–Kac algebra
presented at `ζ` to the specialisation that carries each generator to the one of the same name is a
homomorphism of bialgebras. -/
theorem comul_presented
    (φ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] deConciniKacSpecialization k C ζ)
    (hE : ∀ i, φ (DeConciniKacAlgebra.E C k ζ i) = E k C ζ i)
    (hF : ∀ i, φ (DeConciniKacAlgebra.F C k ζ i) = F k C ζ i)
    (hK : ∀ μ, φ (Uq.K k ζ (RootDatum.rootLattice C) μ) = K k C ζ μ)
    (x : Uq k ζ (RootDatum.rootLattice C)) :
    comul (R := k) (φ x) = TensorProduct.map φ.toLinearMap φ.toLinearMap (comul x) ∧
      counit (R := k) (φ x) = counit (R := k) x := by
  have h1 : (Bialgebra.comulAlgHom k (deConciniKacSpecialization k C ζ)).comp φ =
      (Algebra.TensorProduct.map φ φ).comp
        (Bialgebra.comulAlgHom k (Uq k ζ (RootDatum.rootLattice C))) := by
    refine AlgHom.ext_of_adjoin_eq_top Uq.adjoin_generators ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · exact (congrArg _ (hE i)).trans ((comul_E k C ζ i).trans (by
        rw [← hE, ← hK, ← map_one φ]
        exact (congrArg (Algebra.TensorProduct.map φ φ) (Uq.comul_E i)).symm))
    · exact (congrArg _ (hF i)).trans ((comul_F k C ζ i).trans (by
        rw [← hF, ← hK, ← map_one φ]
        exact (congrArg (Algebra.TensorProduct.map φ φ) (Uq.comul_F i)).symm))
    · exact (congrArg _ (hK μ)).trans ((comul_K k C ζ μ).trans (by
        rw [← hK]
        exact (congrArg (Algebra.TensorProduct.map φ φ) (Uq.comul_K μ)).symm))
  have h2 : (Bialgebra.counitAlgHom k (deConciniKacSpecialization k C ζ)).comp φ =
      Bialgebra.counitAlgHom k (Uq k ζ (RootDatum.rootLattice C)) := by
    refine AlgHom.ext_of_adjoin_eq_top Uq.adjoin_generators ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · exact (congrArg _ (hE i)).trans
        (((counit_generators k C ζ).1 i).trans (Uq.counit_E i).symm)
    · exact (congrArg _ (hF i)).trans
        (((counit_generators k C ζ).2.1 i).trans (Uq.counit_F i).symm)
    · exact (congrArg _ (hK μ)).trans
        (((counit_generators k C ζ).2.2 μ).trans (Uq.counit_K μ).symm)
  exact ⟨DFunLike.congr_fun h1 x, DFunLike.congr_fun h2 x⟩

/-- For quantum `sl₂` and `ζ ≠ 1` the coproduct is not cocommutative. -/
theorem comul_sl2_ne (h : ζ ≠ 1) :
    comul (R := k) (E k (CartanDatum.typeA 1) ζ 0) ≠
      TensorProduct.comm k _ _ (comul (R := k) (E k (CartanDatum.typeA 1) ζ 0)) := by
  obtain ⟨g, hE, hK⟩ := deConciniKacSpecialization.exists_sl2_rep k ζ
  intro h'
  have h1 := congrArg (fun z => LinearMap.mul' k k (TensorProduct.map
    ((Matrix.entryLinearMap k k 0 1).comp g.toLinearMap)
    ((Matrix.entryLinearMap k k 0 0).comp g.toLinearMap) z)) h'
  rw [comul_E] at h1
  simp [hE, hK, h] at h1

end Published3.SpecialisationHopfSanity
