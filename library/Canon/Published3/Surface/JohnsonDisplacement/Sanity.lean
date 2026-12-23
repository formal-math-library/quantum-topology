/-
Tests for the commutator map of the exterior square and for the displacement of a trivector.
-/
import Canon.Lemmas.Links3.Surface.CommutatorCoordinates
import Canon.Published3.Surface.JohnsonDisplacement
import Canon.Surface.JohnsonHomomorphism
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Tests for the displacement of a trivector

Every class of `Γ₂ / Γ₃` comes from the exterior square, and for a free group from one element only.
The elements of `Λ³H` whose displacement is that of a self-map of the group are its values of the
Johnson homomorphism.
-/

namespace Published3.JohnsonDisplacementSanity

open Abelianization (of)
open scoped IsMulCommutative commutatorElement

variable {G : Type*} [Group G]

/-- The wedge of two classes goes to the class of the commutator. -/
theorem commutatorWedge_apply (x y : G) : (commutatorWedge G (exteriorPower.ιMulti ℤ 2
    ![Additive.ofMul (of x), Additive.ofMul (of y)])).toMul.1 = QuotientGroup.mk ⁅x, y⁆ := by
  rw [commutatorWedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Every element of `Γ₂ / Γ₃` comes from the exterior square. -/
theorem commutatorWedge_surjective : Function.Surjective (commutatorWedge G) := by
  let f := (Group.lowerCentralPiece G 1).subtype.comp
    (AddMonoidHom.toMultiplicativeLeft (commutatorWedge G).toAddMonoidHom)
  have h : (⊤ : Subgroup G).lowerCentralSeries 1 ≤
      f.range.comap (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2)) :=
    Subgroup.commutator_le.2 fun x _ y _ => ⟨_, commutatorWedge_apply x y⟩
  rintro ⟨_, z, hz, rfl⟩
  obtain ⟨w, hw⟩ := h hz
  exact ⟨w.toAdd, congrArg Additive.ofMul (Subtype.ext hw)⟩

/-- For a free group the exterior square is `Γ₂ / Γ₃`. -/
theorem commutatorWedge_bijective (X : Type*) :
    Function.Bijective (commutatorWedge (FreeGroup X)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, commutatorWedge_surjective⟩
  have key (f : Fin 2 → Module.Dual ℤ (Additive (Abelianization (FreeGroup X)))) :
      exteriorPower.pairingDual ℤ _ 2 (exteriorPower.ιMulti ℤ 2 f) w = 0 := by
    let k (i : Fin 2) : FreeGroup X →* Multiplicative ℤ :=
      (AddMonoidHom.toMultiplicativeRight (f i).toAddMonoidHom).comp of
    obtain ⟨φ, hφ⟩ := exists_commutatorCoordinate (k 0) (k 1)
    have h : (MonoidHom.toAdditiveLeft φ).toIntLinearMap.comp (commutatorWedge (FreeGroup X)) =
        exteriorPower.pairingDual ℤ _ 2 (exteriorPower.ιMulti ℤ 2 f) := by
      refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (v 0)
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (v 1)
      have hv : v = ![Additive.ofMul (of x), Additive.ofMul (of y)] := by
        ext i
        fin_cases i
        exacts [hx.symm, hy.symm]
      subst hv
      refine (hφ x y _ (commutatorWedge_apply x y)).trans ?_
      simp only [LinearMap.compAlternatingMap_apply, exteriorPower.pairingDual_ιMulti_ιMulti,
        Matrix.det_fin_two]
      change _ = f 0 _ * f 1 _ - f 1 _ * f 0 _
      exact congrArg _ (mul_comm _ _)
    rw [← h, LinearMap.comp_apply, hw, map_zero]
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let b : Module.Basis X ℤ (Additive (Abelianization (FreeGroup X))) :=
    .ofRepr (FreeAbelianGroup.equivFinsupp X).toIntLinearEquiv
  refine (b.exteriorPower 2).ext_elem fun s => ?_
  rw [exteriorPower.basis_repr_apply, map_zero]
  exact key _

/-- **The map in the other direction.**  For a free group, exactly one homomorphism from the
commutator subgroup to the exterior square takes the commutator of any `x` and `y` to the wedge of
their classes, and its kernel is `Γ₃`.  It takes an element to the one whose image is its class. -/
theorem existsUnique_monoidHom (X : Type*) :
    ∃ ψ : commutator (FreeGroup X) →*
        Multiplicative (⋀[ℤ]^2 (Additive (Abelianization (FreeGroup X)))),
      (∀ ψ' : commutator (FreeGroup X) →*
          Multiplicative (⋀[ℤ]^2 (Additive (Abelianization (FreeGroup X)))),
        ψ' = ψ ↔ ∀ x y, ψ' ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ =
          .ofAdd (exteriorPower.ιMulti ℤ 2 ![Additive.ofMul (of x), Additive.ofMul (of y)])) ∧
      (∀ z, (commutatorWedge (FreeGroup X) (ψ z).toAdd).toMul.1 = QuotientGroup.mk z.1) ∧
      ∀ z, ψ z = 1 ↔ z.1 ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries 2 := by
  let e := LinearEquiv.ofBijective _ (commutatorWedge_bijective X)
  let q : commutator (FreeGroup X) →* Group.lowerCentralPiece (FreeGroup X) 1 :=
    (QuotientGroup.mk' _).subgroupMap _
  let ψ := (AddMonoidHom.toMultiplicativeRight e.symm.toAddMonoidHom).comp q
  have hψ (z) : commutatorWedge (FreeGroup X) (ψ z).toAdd = .ofMul (q z) := e.apply_symm_apply _
  have hc (x y : FreeGroup X) :
      ψ ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ = .ofAdd
        (exteriorPower.ιMulti ℤ 2 ![Additive.ofMul (of x), Additive.ofMul (of y)]) :=
    e.injective ((hψ _).trans
      (congrArg Additive.ofMul (Subtype.ext (commutatorWedge_apply x y).symm)))
  refine ⟨ψ, fun ψ' => ⟨fun h => h ▸ hc, fun h => ?_⟩, fun z => ?_, fun z => ?_⟩
  · have hle : commutator (FreeGroup X) ≤ (ψ'.eqLocus ψ).map (commutator (FreeGroup X)).subtype :=
      Subgroup.commutator_le.2 fun x _ y _ => ⟨⟨⁅x, y⁆, _⟩, (h x y).trans (hc x y).symm, rfl⟩
    ext1 z
    obtain ⟨w, hw, hwz⟩ := hle z.2
    exact Subtype.ext hwz ▸ hw
  · rw [hψ]
    rfl
  · rw [← QuotientGroup.eq_one_iff, ← toAdd_eq_zero, ← e.map_eq_zero_iff]
    exact (hψ z).congr_left.trans (ofMul_eq_zero.trans Subtype.ext_iff)

/-- The value on a wedge of three classes. -/
theorem johnsonDisplacement_apply (Q : LinearMap.BilinForm ℤ (Additive (Abelianization G)))
    (a b c h : Additive (Abelianization G)) :
    johnsonDisplacement Q (exteriorPower.ιMulti ℤ 3 ![a, b, c]) h =
      Q a h • commutatorWedge G (exteriorPower.ιMulti ℤ 2 ![b, c]) +
      Q b h • commutatorWedge G (exteriorPower.ιMulti ℤ 2 ![c, a]) +
      Q c h • commutatorWedge G (exteriorPower.ιMulti ℤ 2 ![a, b]) := by
  simp only [johnsonDisplacement, commutatorWedge,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Every element of the exterior square is a sum of wedges of classes of the group. -/
theorem exists_eq_sum (u : ⋀[ℤ]^2 (Additive (Abelianization G))) : ∃ (n : ℕ) (y z : Fin n → G),
    u = ∑ i, exteriorPower.ιMulti ℤ 2 ![Additive.ofMul (of (y i)), Additive.ofMul (of (z i))] := by
  have hu : u ∈ Submodule.span ℤ (Set.range (exteriorPower.ιMulti ℤ 2)) :=
    exteriorPower.ιMulti_span ℤ 2 (Additive (Abelianization G)) ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, rfl⟩ := hu
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (v 0)
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (v 1)
    refine ⟨1, fun _ => x, fun _ => y, ?_⟩
    rw [Fin.sum_univ_one]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    exacts [hx.symm, hy.symm]
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, rfl⟩
  | add u u' _ _ hu hu' =>
    obtain ⟨n, y, z, rfl⟩ := hu
    obtain ⟨n', y', z', rfl⟩ := hu'
    exact ⟨n + n', Fin.append y y', Fin.append z z', by simp [Fin.sum_univ_add]⟩
  | smul r u _ hu =>
    obtain ⟨n, y, z, rfl⟩ := hu
    refine ⟨n, fun i => y i ^ r, z, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (exteriorPower.ιMulti ℤ 2).map_update_smul
      ![Additive.ofMul (of (y i)), Additive.ofMul (of (z i))] 0 r (Additive.ofMul (of (y i)))
    rw [show Function.update ![Additive.ofMul (of (y i)), Additive.ofMul (of (z i))] 0
      (Additive.ofMul (of (y i))) = _ from Function.update_eq_self 0 _] at h
    refine h.symm.trans (congrArg _ (funext fun j => ?_))
    fin_cases j
    exacts [congrArg Additive.ofMul (map_zpow of (y i) r).symm, rfl]

/-- The sum of some wedges goes to the class of the product of the commutators. -/
theorem commutatorWedge_sum {n : ℕ} (y z : Fin n → G) : (commutatorWedge G (∑ i,
    exteriorPower.ιMulti ℤ 2 ![Additive.ofMul (of (y i)), Additive.ofMul (of (z i))])).toMul.1 =
      QuotientGroup.mk ((List.ofFn fun i => ⁅y i, z i⁆).prod) := by
  rw [map_sum, toMul_sum, ← List.prod_ofFn, ← Subgroup.subtype_apply, map_list_prod,
    List.map_ofFn, ← QuotientGroup.mk'_apply, map_list_prod, List.map_ofFn]
  exact congrArg (fun l => (List.ofFn l).prod) (funext fun i => commutatorWedge_apply (y i) (z i))

/-- The displacement at one class is given by the contraction. -/
theorem exists_contraction (Q : LinearMap.BilinForm ℤ (Additive (Abelianization G)))
    (h : Additive (Abelianization G)) (t : ⋀[ℤ]^3 (Additive (Abelianization G))) :
    ∃ u : ⋀[ℤ]^2 (Additive (Abelianization G)),
      (u : ExteriorAlgebra ℤ (Additive (Abelianization G))) =
        CliffordAlgebra.contractLeft (Q.flip h) (t : ExteriorAlgebra ℤ _) ∧
      johnsonDisplacement Q t h = commutatorWedge G u := by
  have ht : t ∈ Submodule.span ℤ (Set.range (exteriorPower.ιMulti ℤ 3)) :=
    exteriorPower.ιMulti_span ℤ 3 (Additive (Abelianization G)) ▸ Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨v, rfl⟩ := ht
    have hv : v = ![v 0, v 1, v 2] := by
      ext i
      fin_cases i <;> rfl
    refine ⟨Q (v 0) h • exteriorPower.ιMulti ℤ 2 ![v 1, v 2] +
      Q (v 1) h • exteriorPower.ιMulti ℤ 2 ![v 2, v 0] +
      Q (v 2) h • exteriorPower.ιMulti ℤ 2 ![v 0, v 1], ?_, ?_⟩
    · have hc (a b : Additive (Abelianization G)) : (exteriorPower.ιMulti ℤ 2 ![a, b] :
          ExteriorAlgebra ℤ (Additive (Abelianization G))) =
            ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ b := by
        simp [ExteriorAlgebra.ιMulti_succ_apply]
      have hs := ExteriorAlgebra.ι_add_mul_swap (R := ℤ) (v 0) (v 2)
      have ht : (exteriorPower.ιMulti ℤ 3 v : ExteriorAlgebra ℤ (Additive (Abelianization G))) =
          ExteriorAlgebra.ι ℤ (v 0) * (ExteriorAlgebra.ι ℤ (v 1) * ExteriorAlgebra.ι ℤ (v 2)) := by
        simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
      rw [ht]
      rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul,
        CliffordAlgebra.contractLeft_ι, mul_sub, mul_smul_comm, ← Algebra.commutes,
        ← Algebra.smul_def, mul_smul_comm]
      have hQ (a : Additive (Abelianization G)) : Q.flip h a = Q a h := rfl
      simp only [Submodule.coe_add, Submodule.coe_smul, hc, hQ]
      rw [eq_neg_of_add_eq_zero_right hs]
      module
    · rw [hv, johnsonDisplacement_apply, map_add, map_add, map_smul, map_smul, map_smul]
      rfl
  | zero => exact ⟨0, by simp, by rw [map_zero, map_zero, LinearMap.zero_apply]⟩
  | add t t' _ _ ht ht' =>
    obtain ⟨u, hu, hu'⟩ := ht
    obtain ⟨w, hw, hw'⟩ := ht'
    exact ⟨u + w, by simp [hu, hw], by rw [map_add, map_add, LinearMap.add_apply, hu', hw']⟩
  | smul r t _ ht =>
    obtain ⟨u, hu, hu'⟩ := ht
    refine ⟨r • u, ?_, by rw [map_smul, map_smul, LinearMap.smul_apply, hu']⟩
    rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, hu]

/-- **The Johnson homomorphism.**  An element of `Λ³H` is the value at a self-map `θ` of the group
exactly when the displacement that it describes is that of `θ`. -/
theorem isJohnsonValue_iff (Q : LinearMap.BilinForm ℤ (Additive (Abelianization G))) (θ : G → G)
    (t : ⋀[ℤ]^3 (Additive (Abelianization G))) :
    Surface.IsJohnsonValue (fun x => Additive.ofMul (of x)) Q θ t ↔
      ∀ x, (johnsonDisplacement Q t (Additive.ofMul (of x))).toMul.1 =
        QuotientGroup.mk (θ x * x⁻¹) := by
  refine forall_congr' fun x => ?_
  obtain ⟨u, hu, h⟩ := exists_contraction Q (Additive.ofMul (of x)) t
  rw [h, ← hu]
  have hc {n : ℕ} (y z : Fin n → G) : ((∑ i, exteriorPower.ιMulti ℤ 2
      ![Additive.ofMul (of (y i)), Additive.ofMul (of (z i))] :
        ⋀[ℤ]^2 (Additive (Abelianization G))) : ExteriorAlgebra ℤ (Additive (Abelianization G))) =
          ∑ i, ExteriorAlgebra.ι ℤ (Additive.ofMul (of (y i))) *
            ExteriorAlgebra.ι ℤ (Additive.ofMul (of (z i))) := by
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [ExteriorAlgebra.ιMulti_succ_apply]
  constructor
  · rintro ⟨n, y, z, h1, h2⟩
    rw [← hc] at h2
    rw [← Subtype.ext h2, commutatorWedge_sum]
    exact (mul_inv_eq_one.1 ((QuotientGroup.eq_one_iff _).2 h1)).symm
  · intro h1
    obtain ⟨n, y, z, rfl⟩ := exists_eq_sum u
    rw [commutatorWedge_sum] at h1
    exact ⟨n, y, z, (QuotientGroup.eq_one_iff _).1 (mul_inv_eq_one.2 h1.symm), (hc y z).symm⟩

end Published3.JohnsonDisplacementSanity
