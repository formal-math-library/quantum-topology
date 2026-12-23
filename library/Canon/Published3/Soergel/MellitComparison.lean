import Canon.Soergel.MellitHomology
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.MellitComplex

/-!
# Mellit's triply graded homology and the usual one

Mellit's Hochschild cohomology of a bimodule over `R ⊗_{R^S} R` is computed from the exterior powers
of the space `V = ⊕ k e_i / ∑ e_i`. Applied to the terms of a complex of bimodules it gives a
complex of bigraded modules, and Mellit's triply graded homology is the homology of this complex.
The classes of all the `e_i` but the last one form a basis of `V`. In this basis the complex on the
exterior powers of `V` is the Koszul complex of the operators `m ↦ x_i m - m x_i` for all the
variables but the last one, so Mellit's triply graded homology is the triply graded homology taken
without the last variable.

## Main definitions

* `Published3.Soergel.mellitHomology M a j b`: the homology of the maps that the differential of `M`
  induces on Mellit's Hochschild cohomology, identified with Mellit's triply graded homology.
* `Published3.Soergel.mellitFirstVariables M hM a j b`: Mellit's triply graded homology, identified
  with the triply graded homology with respect to all the variables but the last one.
-/

namespace Published3.Soergel

open _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The class in Mellit's triply graded homology of an element of Mellit's Hochschild cohomology on
which the map induced by the differential vanishes. -/
noncomputable def mellitClass (a j b : ℤ) :
    ↥(LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl)) →ₗ[k] mellitHHH M a j b :=
  HHH.ofCentral (M.mellitComplex j) a b ∘ₗ
    (mellitLof M a j b ∘ₗ Submodule.subtype _).codRestrict _ fun x => by
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [center_mellitComplex]
        exact LinearMap.mem_range_self _ _
      · rw [LinearMap.mem_ker, LinearMap.comp_apply,
          mellitComplex_d_mellitLof M a j b (b + 1) rfl, Submodule.subtype_apply,
          LinearMap.mem_ker.mp x.2, map_zero]

theorem mellitClass_surjective (a j b : ℤ) : Function.Surjective (mellitClass M a j b) := by
  intro y
  obtain ⟨⟨v, hv⟩, rfl⟩ := HHH.ofCentral_surjective (M.mellitComplex j) a b y
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
  rw [center_mellitComplex] at hv1
  obtain ⟨x, rfl⟩ := hv1
  rw [LinearMap.mem_ker, mellitComplex_d_mellitLof M a j b (b + 1) rfl] at hv2
  exact ⟨⟨x, mellitLof_injective M a j (b + 1) (hv2.trans (map_zero _).symm)⟩, rfl⟩

theorem ker_mellitClass (a j b : ℤ) :
    LinearMap.ker (mellitClass M a j b) =
      (LinearMap.range (M.mellitHochschildMap a j (b - 1) b (sub_add_cancel b 1))).submoduleOf
        (LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl)) := by
  ext x
  refine (HHH.ofCentral_eq_zero_iff (M.mellitComplex j) a b _).trans ?_
  constructor
  · rintro ⟨w, hw, h⟩
    rw [center_mellitComplex] at hw
    obtain ⟨y, rfl⟩ := hw
    rw [mellitComplex_d_mellitLof M a j (b - 1) b (sub_add_cancel b 1)] at h
    exact ⟨y, mellitLof_injective M a j b h⟩
  · rintro ⟨y, hy⟩
    refine ⟨mellitLof M a j (b - 1) y, ?_, ?_⟩
    · rw [center_mellitComplex]
      exact LinearMap.mem_range_self _ _
    · rw [mellitComplex_d_mellitLof M a j (b - 1) b (sub_add_cancel b 1), hy]
      rfl

/-- **Mellit's triply graded homology is the homology of Hochschild cohomology.** Let `M` be a
complex of bimodules. In every internal degree `a` and Hochschild degree `j` the differential of `M`
induces maps on Mellit's Hochschild cohomology of the terms of `M`. Mellit's triply graded homology
in homological degree `b` is the kernel of the map out of the group at `b` modulo the image of the
map into it. The isomorphism sends an element of the kernel to its class.

See more: mellit-homology-of-torus-knots p.1
See more: mellit-homology-of-torus-knots p.2 -/
noncomputable def mellitHomology (a j b : ℤ) :
    (↥(LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl)) ⧸
      (LinearMap.range (M.mellitHochschildMap a j (b - 1) b (sub_add_cancel b 1))).submoduleOf
        (LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl))) ≃ₗ[k] mellitHHH M a j b :=
  (Submodule.quotEquivOfEq _ _ (ker_mellitClass M a j b).symm).trans
    ((mellitClass M a j b).quotKerEquivOfSurjective (mellitClass_surjective M a j b))

/-- The class of `e_i` in the space `V = ⊕ k e_i / ∑ e_i`, for a variable that is not the last one.
-/
def firstVector (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) : mellitSpace k n :=
  Submodule.Quotient.mk (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)

theorem mellitBasis_eq_firstVector (i : Fin (n - 1)) : mellitBasis k n i = firstVector k n i := by
  rw [mellitBasis_apply]
  refine congrArg Submodule.Quotient.mk (funext fun l => ?_)
  simp only [mellitExtend, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff,
    Fin.val_castLE]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact absurd (h2 ▸ i.isLt) h1
  · rfl

/-- The complex `M` without the last variable. -/
abbrev firstVariables : BimoduleComplex k (n - 1) :=
  M.restrictVariables (Fin.castLE (Nat.sub_le n 1))

/-- The values of an alternating map from `V` at the classes of the `e_i` but the last one: the
family that takes the value `φ (e_i, e_j, …)` at the set of variables `x_i, x_j, …` with
`i < j < …`. -/
noncomputable def firstValues :
    M.MellitCochains →ₗ[k] Finset (Fin (n - 1)) → (firstVariables M).carrier where
  toFun φ I := M.balancedPart.subtype (φ I.card fun q => firstVector k n (I.orderEmbOfFin rfl q))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem firstValues_eq_mellitEval : firstValues M = M.mellitEval := by
  refine LinearMap.ext fun φ => funext fun I => ?_
  refine congrArg (fun v => M.balancedPart.subtype (φ I.card v)) (funext fun q => ?_)
  exact (mellitBasis_eq_firstVector _).symm

theorem koszulD_firstValues (φ : M.MellitCochains) :
    (firstVariables M).koszulD (firstValues M φ) = firstValues M (M.mellitD φ) := by
  rw [firstValues_eq_mellitEval]
  funext I
  exact (koszulD_apply (firstVariables M) (M.mellitEval φ) I).trans
    (M.mellitEval_mellitD_apply φ I).symm

theorem firstValues_mem_hochschildCochain {a j b : ℤ} {φ : M.MellitCochains}
    (hφ : φ ∈ M.mellitCochain a j b) :
    firstValues M φ ∈ (firstVariables M).hochschildCochain a j b := by
  rw [firstValues_eq_mellitEval]
  exact (M.mellitEval_mem_hochschildCochain_iff φ a j b).mpr hφ

theorem firstValues_mem_hochschildCocycle {a j b : ℤ} {φ : M.MellitCochains}
    (hφ : φ ∈ M.mellitCocycle a j b) :
    firstValues M φ ∈ (firstVariables M).hochschildCocycle a j b := by
  refine Submodule.mem_inf.mpr ⟨firstValues_mem_hochschildCochain M (Submodule.mem_inf.mp hφ).1,
    LinearMap.mem_ker.mpr ((koszulD_firstValues M φ).trans ?_)⟩
  rw [LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2, map_zero]

/-- The map from Mellit's Hochschild cohomology to the Hochschild cohomology without the last
variable: it takes the values of a cocycle at the classes of the `e_i` but the last one. -/
noncomputable def firstValuesMap (a j b : ℤ) :
    M.mellitHochschildCohomology a j b →ₗ[k] (firstVariables M).hochschildCohomology a j b :=
  Submodule.mapQ _ _
    ((firstValues M).restrict (p := M.mellitCocycle a j b)
      (q := (firstVariables M).hochschildCocycle a j b)
      fun _ => firstValues_mem_hochschildCocycle M)
    (by
      rintro ⟨_, _⟩ ⟨ψ, hψ, rfl⟩
      exact ⟨firstValues M ψ, firstValues_mem_hochschildCochain M hψ, koszulD_firstValues M ψ⟩)

variable {M}

theorem firstValuesMap_bijective
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) (a j b : ℤ) :
    Function.Bijective (firstValuesMap M a j b) := by
  have h : ∀ x, firstValuesMap M a j b x = M.mellitHochschildCohomologyEquiv hM a j b x := by
    intro x
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.congr_fun (firstValues_eq_mellitEval M) φ))
  have h' : ⇑(firstValuesMap M a j b) = M.mellitHochschildCohomologyEquiv hM a j b := funext h
  rw [h']
  exact (M.mellitHochschildCohomologyEquiv hM a j b).bijective

theorem hochschildMap_firstValuesMap (a j b b' : ℤ) (h : b + 1 = b')
    (x : M.mellitHochschildCohomology a j b) :
    (firstVariables M).hochschildMap a j b b' h (firstValuesMap M a j b x) =
      firstValuesMap M a j b' (M.mellitHochschildMap a j b b' h x) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

variable (M)

/-- The isomorphism that the map on Hochschild cohomology induces on the homology of the
differential of `M`. -/
noncomputable def firstValuesHomology
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) (a j b : ℤ) :
    (↥(LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl)) ⧸
      (LinearMap.range (M.mellitHochschildMap a j (b - 1) b (sub_add_cancel b 1))).submoduleOf
        (LinearMap.ker (M.mellitHochschildMap a j b (b + 1) rfl))) ≃ₗ[k]
      HHH (firstVariables M) a j b :=
  subquotientEquiv (LinearEquiv.ofBijective _ (firstValuesMap_bijective hM a j b)) _ _ _ _
    (map_ker_of_comm _ (LinearEquiv.ofBijective _ (firstValuesMap_bijective hM a j (b + 1))) _ _
      (hochschildMap_firstValuesMap a j b (b + 1) rfl))
    (map_range_of_comm (LinearEquiv.ofBijective _ (firstValuesMap_bijective hM a j (b - 1))) _ _ _
      (hochschildMap_firstValuesMap a j (b - 1) b (sub_add_cancel b 1)))

/-- **Mellit's triply graded homology in the first variables.** Let `M` be a complex of bimodules
over the polynomial ring in `n` variables on which every symmetric polynomial acts in the same way
from the left and from the right, that is, a complex of modules over `R ⊗_{R^S} R`. Mellit's triply
graded homology of `M` is the triply graded homology of `M` without the last variable: `M` is
regarded as a complex of bimodules over the polynomial ring in the first `n - 1` variables. The
isomorphism is induced by the map that sends a cocycle, an alternating map from
`V = ⊕ k e_i / ∑ e_i`, to its values at the classes of the first `n - 1` of the `e_i`, which are a
basis of `V`.

See more: standard notion (the Koszul complex of the basis `e_1`, …, `e_{n-1}` of `V`) -/
noncomputable def mellitFirstVariables
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) (a j b : ℤ) :
    mellitHHH M a j b ≃ₗ[k] HHH (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))) a j b :=
  (mellitHomology M a j b).symm.trans (firstValuesHomology M hM a j b)

end Published3.Soergel
