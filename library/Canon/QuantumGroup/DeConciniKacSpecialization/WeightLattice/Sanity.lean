/-
Tests for the lattice data of the weight lattice.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.DCK.WeightLattice
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Published3.QuantumGroup.WeightLatticeDatum
import Canon.QuantumGroup.DeConciniKacSpecialization.WeightLattice

/-!
# Tests for the lattice data of the weight lattice

* The distinguished elements are the simple roots, and the pairings are the values of the invariant
  form.
* They are the lattice data of the weight lattice of a realization.
* The algebra with the torus of these lattice data is the simply connected De Concini–Kac algebra.
* In type `A₁` half the simple root is a weight, of pairing `1`.
-/

noncomputable section

namespace QuantumGroup.RealWeightDatumSanity

open Uq

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType)

/-- The distinguished elements are the simple roots. -/
theorem coe_root (i : I) : ((C.realWeightDatum hC).root i : I → ℝ) = Pi.single i 1 :=
  rfl

/-- The pairing of a weight `λ` with `α_i` is `(λ, α_i)`. -/
theorem coe_pairing (x : C.realWeightLattice) (i : I) :
    ((C.realWeightDatum hC).pairing i x : ℝ) = C.realForm x (Pi.single i 1) := by
  obtain ⟨n, hn⟩ := C.exists_realForm_single_eq hC x i
  rw [hn]
  exact congrArg _ ((congrArg Int.floor hn).trans (Int.floor_intCast n))

/-- These are the lattice data of the weight lattice of a realization, whose elements are the linear
forms on the Cartan subalgebra with integer values on the simple coroots. -/
theorem exists_addEquiv_weightLatticeDatum {h : Type*} [AddCommGroup h] [Module ℂ h]
    (Rz : Realization C h) :
    ∃ e : C.realWeightLattice ≃+ Rz.weightLattice,
      (∀ i, e ((C.realWeightDatum hC).root i) = (Published3.weightLatticeDatum Rz).root i) ∧
      ∀ i x, (Published3.weightLatticeDatum Rz).pairing i (e x) =
        (C.realWeightDatum hC).pairing i x := by
  obtain ⟨f, hf, hroot, hpair⟩ := C.exists_realWeightLattice_hom hC
  have hrank : (C.cartan.map (Int.cast : ℤ → ℂ)).rank = Fintype.card I := by
    refine Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
    have h1 := (Int.castRingHom ℂ).map_det C.cartan
    rw [isUnit_iff_ne_zero]
    exact h1 ▸ Int.cast_ne_zero.mpr hC.det_cartan_pos.ne'
  have hfin : Module.rank ℂ h = Fintype.card I := by
    have h1 := Rz.rank_add_rank
    rw [hrank, two_mul, Nat.cast_add] at h1
    exact Cardinal.eq_of_add_eq_add_right h1 (Cardinal.natCast_lt_aleph0)
  have : FiniteDimensional ℂ h := Module.rank_lt_aleph0_iff.mp (hfin ▸ Cardinal.natCast_lt_aleph0)
  let b := basisOfLinearIndependentOfCardEqFinrank' Rz.coroot Rz.linearIndependent_coroot
    (Module.finrank_eq_of_rank_eq hfin).symm
  have hb (i) : b i = Rz.coroot i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i
  let g : Rz.weightLattice →+ (I → ℤ) := AddMonoidHom.pi (Published3.corootValue Rz)
  have hg (γ : Rz.weightLattice) (i) : ((g γ i : ℤ) : ℂ) = (γ : Module.Dual ℂ h) (b i) :=
    (Published3.coe_corootValue Rz i γ).trans (congrArg _ (hb i).symm)
  have hbij : Function.Bijective g := by
    refine ⟨fun γ δ hγ => Subtype.ext (b.ext fun i => ?_), fun m => ?_⟩
    · rw [← hg, ← hg, hγ]
    · have hm (i) : b.constr ℂ (fun j => (m j : ℂ)) (Rz.coroot i) = m i := by
        rw [← hb, b.constr_basis]
      refine ⟨⟨b.constr ℂ fun j => (m j : ℂ), fun i => ⟨m i, hm i⟩⟩, funext fun i => ?_⟩
      exact Int.cast_injective (α := ℂ) ((Published3.coe_corootValue Rz i _).trans (hm i))
  let F := AddEquiv.ofBijective f hf
  let G := AddEquiv.ofBijective g hbij
  refine ⟨F.trans G.symm, fun i => G.injective ?_, fun i x => ?_⟩
  · refine (G.apply_symm_apply _).trans ((hroot i).trans (funext fun j => ?_))
    refine Int.cast_injective (α := ℂ) (Eq.symm ?_)
    exact (Published3.coe_corootValue Rz j _).trans (Rz.root_coroot j i)
  · refine Eq.trans ?_ (hpair i x)
    have h1 : g (G.symm (F x)) = f x := G.apply_symm_apply _
    rw [← h1]
    rfl

/-- The algebra with the torus of the weight lattice is the simply connected De Concini–Kac algebra,
where the torus element of a weight `λ` is indexed by the values `m_i` of `λ` on the simple
coroots: `(λ, α_i) = d_i m_i`. -/
theorem exists_algEquiv_simplyConnectedSpecialization (k : Type*) [Field k] (ζ : kˣ)
    (hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1) :
    ∃ e : latticeSpecialization k (C.realWeightDatum hC) ζ ≃ₐ[k]
        simplyConnectedSpecialization k C ζ hζ,
      (∀ i, e (latticeSpecialization.E k _ ζ i) = simplyConnectedSpecialization.E k C ζ hζ i) ∧
      (∀ i, e (latticeSpecialization.F k _ ζ i) = simplyConnectedSpecialization.F k C ζ hζ i) ∧
      ∀ (x : C.realWeightLattice) (m : I → ℤ),
        (∀ i, C.realForm x (Pi.single i 1) = C.d i * m i) →
          e (latticeSpecialization.K k _ ζ x) = simplyConnectedSpecialization.K k C ζ hζ m := by
  obtain ⟨f, hf, hroot, hpair⟩ := C.exists_realWeightLattice_hom hC
  refine ⟨AlgEquiv.ofBijective (latticeSpecialization.map f hroot hpair)
    (latticeSpecialization.map_bijective f hroot hpair ζ hf), latticeSpecialization.map_E f _ _,
    latticeSpecialization.map_F f _ _, fun x m hm => ?_⟩
  have h : f x = m := funext fun i => by
    have h1 : ((C.d i * f x i : ℤ) : ℝ) = C.realForm x (Pi.single i 1) :=
      (congrArg Int.cast (hpair i x)).trans (coe_pairing C hC x i)
    rw [hm, Int.cast_mul, Int.cast_natCast] at h1
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr (C.d_pos i).ne') h1
  exact (latticeSpecialization.map_K f _ _ x).trans (congrArg _ h)

/-- In type `A₁` half the simple root is a weight, and its pairing with the simple root is `1`. -/
theorem exists_half_root :
    ∃ x : (CartanDatum.typeA 1).realWeightLattice, (x : Fin 1 → ℝ) = (fun _ => 1 / 2) ∧
      2 • x = ((CartanDatum.typeA 1).realWeightDatum (CartanDatum.isFiniteType_typeA 1)).root 0 ∧
      ((CartanDatum.typeA 1).realWeightDatum (CartanDatum.isFiniteType_typeA 1)).pairing 0 x =
        1 := by
  have h (j : Fin 1) : (CartanDatum.typeA 1).realForm (fun _ => 1 / 2) (Pi.single j 1) = 1 := by
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    have hc : (CartanDatum.typeA 1).cartan 0 0 = 2 := rfl
    simp [CartanDatum.realForm, Subsingleton.elim j 0, hd, hc]
  let x : (CartanDatum.typeA 1).realWeightLattice :=
    ⟨fun _ => 1 / 2, AddSubgroup.subset_closure ⟨0, fun j => by
      rw [h, if_pos (Subsingleton.elim _ _)]
      exact Nat.cast_one.symm⟩⟩
  refine ⟨x, rfl, Subtype.ext (funext fun j => ?_), ?_⟩
  · rw [coe_root, Subsingleton.elim j 0, Pi.single_eq_same, two_nsmul]
    exact add_halves (1 : ℝ)
  · have h1 := (coe_pairing _ (CartanDatum.isFiniteType_typeA 1) x 0).trans (h 0)
    exact_mod_cast h1

end QuantumGroup.RealWeightDatumSanity

end
