/-
Tests for the natural module of quantum `sl₂` with divided powers.
-/
import Canon.Lemmas.Links3.QuantumSl2.TiltingFunctor
import Canon.Published.QuantumGroup.FundamentalTilting
import Canon.Published3.RestrictedSl2.NaturalModule
import Canon.RepresentationTheory.QuantumGroup.Forms.StandardRep
import Canon.Tilting.Category.Sanity

/-!
# Tests

* The generators `E`, `F`, `K` act as on the standard representation of the quantum group without
  divided powers; the higher divided powers act by zero.
* The natural module is the Weyl module of highest weight one; it is simple; a module on which `E`
  acts by zero is not isomorphic to it.
* As a tilting module it is the indecomposable one of highest weight one, and the fundamental one
  among the tilting modules that are given by matrices.
-/

namespace Published3.RestrictedSl2.NaturalModuleSanity

open QuantumGroup CategoryTheory

universe u

variable {k : Type u} [Field k] (ζ : kˣ)

/-- The generators `E`, `F` and `K` act as on the standard representation of the quantum group of
`sl₂` without divided powers. -/
theorem generators_eq_standardRep :
    (naturalModule ζ).ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ 0 1) =
        Uqsl2.standardRep ζ (UqAt.gen _ 1 ζ (.E ())) ∧
      (naturalModule ζ).ρ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ 0 1) =
        Uqsl2.standardRep ζ (UqAt.gen _ 1 ζ (.F ())) ∧
      (naturalModule ζ).ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ
          ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) =
        Uqsl2.standardRep ζ (UqAt.gen _ 1 ζ (.K ())) := by
  have hg : ∀ g : Gen Unit, Uqsl2.standardRep ζ (UqAt.gen _ 1 ζ g) =
      Matrix.toLinAlgEquiv' (Uqsl2.standardMatrix ζ g) := by
    intro g
    refine LinearMap.ext fun v => ?_
    simp [Uqsl2.standardRep, UqAt.gen]
  refine ⟨?_, ?_, ?_⟩
  · rw [hg]
    refine congrArg Matrix.toLinAlgEquiv' ((naturalMatrix_E k ζ 0 1).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [WeightData.nat2E, Uqsl2.standardMatrix, Matrix.single]
  · rw [hg]
    refine congrArg Matrix.toLinAlgEquiv' ((naturalMatrix_F k ζ 0 1).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [WeightData.nat2F, Uqsl2.standardMatrix, Matrix.single]
  · rw [hg]
    refine congrArg Matrix.toLinAlgEquiv' ((naturalMatrix_K k ζ _).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Uqsl2.standardMatrix]

/-- The divided powers `E^(r)` and `F^(r)` with `r ≥ 2` act by zero. -/
theorem dividedPower_eq_zero {r : ℕ} (hr : 2 ≤ r) :
    (naturalModule ζ).ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ 0 r) =
        0 ∧
      (naturalModule ζ).ρ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ 0 r) =
        0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact ⟨(congrArg Matrix.toLinAlgEquiv' (naturalMatrix_E k ζ 0 (r + 2))).trans (map_zero _),
    (congrArg Matrix.toLinAlgEquiv' (naturalMatrix_F k ζ 0 (r + 2))).trans (map_zero _)⟩

/-- The natural module is the Weyl module of highest weight one. -/
theorem nonempty_iso_rankOneWeyl :
    Nonempty (naturalModule ζ ≅ Tilting.rankOneWeyl (CartanDatum.typeA 1) ζ 1) :=
  ⟨(weylIso ζ).symm⟩

/-- The natural module is simple: a subspace that is stable under the quantum group is zero or
everything. -/
theorem stable_eq_bot_or_eq_top (W : Submodule k (Fin 2 → k))
    (h : ∀ u, ∀ w ∈ W, (naturalModule ζ).ρ u w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have h' : ∀ u, ∀ w ∈ W, naturalAction k ζ u w ∈ W := h
  have h01 : Pi.single 0 1 ∈ W → W = ⊤ := by
    intro h0
    have h1 : Pi.single 1 1 ∈ W := by
      have := h' (RestrictedUq.F _ k ζ 0 1) _ h0
      rwa [naturalAction_F_zero, if_neg one_ne_zero, if_pos rfl] at this
    refine eq_top_iff.2 fun v _ => ?_
    rw [pi_eq_sum_univ' v, Fin.sum_univ_two]
    exact W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)
  by_contra! hW
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW.1
  by_cases h1 : w 1 = 0
  · have hw' : w = w 0 • Pi.single 0 1 := by
      ext j
      fin_cases j <;> simp [h1]
    have h0 : w 0 ≠ 0 := fun h0 => hw0 (by rw [hw', h0, zero_smul])
    rw [hw'] at hw
    exact hW.2 (h01 ((W.smul_mem_iff h0).1 hw))
  · have := h' (RestrictedUq.E _ k ζ 0 1) _ hw
    rw [naturalAction_E_one_apply, ← mul_one (w 1), ← smul_eq_mul, Pi.single_smul] at this
    exact hW.2 (h01 ((W.smul_mem_iff h1).1 this))

/-- A module on which `E` acts by zero, such as a sum of trivial modules, is not isomorphic to the
natural module. -/
theorem isEmpty_iso_of_E_eq_zero
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ))
    (hM : M.ρ (RestrictedUq.E _ k ζ 0 1) = 0) : IsEmpty (naturalModule ζ ≅ M) := by
  refine ⟨fun e => ?_⟩
  have h := Hopf.IsRepHom.apply e.inv.2 (RestrictedUq.E _ k ζ 0 1) (e.hom.1 (Pi.single 1 1))
  have h1 : e.inv.1 (e.hom.1 (Pi.single 1 1)) = Pi.single 1 1 :=
    LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) _
  rw [hM, LinearMap.zero_apply, map_zero, h1] at h
  have h2 : (0 : Fin 2 → k) = Pi.single 0 1 := h.trans (naturalAction_E_one k ζ 0 1)
  exact zero_ne_one ((congrFun h2 0).trans (Pi.single_eq_same 0 1))

variable [Algebra ℚ k]

/-- The natural module is the indecomposable tilting module of highest weight one. -/
theorem isIndecomposableTilting :
    Tilting.IsIndecomposableTilting (CartanDatum.typeA 1) ζ (fun _ => 1)
      (naturalTilting ζ).obj :=
  Tilting.CategorySanity.isIndecomposableTilting_of_iso _ ζ (weylIso ζ)
    (Tilting.CategorySanity.isIndecomposableTilting_rankOneWeyl_one (CartanDatum.typeA 1) ζ)

/-- The functor that reads matrices of divided powers as a representation takes the fundamental
tilting module to the natural module. -/
theorem toRep_fundamentalTilting :
    ((QuantumSl2.toRep ζ).obj (Published.QuantumGroup.fundamentalTilting ζ)).obj =
      (naturalTilting ζ).obj :=
  congrArg (QuantumSl2.column (QuantumSl2.LusztigModule.std ζ))
    ((QuantumSl2.isLusztigAction_action (Published.QuantumGroup.fundamentalTilting ζ)).unique
      QuantumSl2.isLusztigAction_std)

end Published3.RestrictedSl2.NaturalModuleSanity
