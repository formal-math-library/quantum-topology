import Canon.RepresentationTheory.RepresentationRing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Complex.Module

open CategoryTheory Complex

namespace Quaternion

/-- Pin(2) = {e^{iθ}} ∪ {j e^{iθ}}, the subgroup of the unit quaternions whose elements lie in
ℝ + ℝi (the circle S¹) or in ℝj + ℝk (the coset jS¹).
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered (property (III)).
Catalogue: ht-def-pin-2-group-2. -/
def pin2 : Subgroup (unitary ℍ[ℝ]) where
  carrier := {q | ((q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0) ∨
    ((q : ℍ[ℝ]).re = 0 ∧ (q : ℍ[ℝ]).imI = 0)}
  mul_mem' := by
    rintro a b (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩) <;>
      simp only [Set.mem_ofPred_eq, Submonoid.coe_mul, imJ_mul, h3, mul_zero, h4, sub_self, h1,
        zero_mul, add_zero, h2, imK_mul, and_self, re_mul, sub_zero, imI_mul, true_or, or_true,
        zero_add, zero_sub]
  one_mem' := Or.inl ⟨rfl, rfl⟩
  inv_mem' := by
    rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      simp only [← Unitary.star_eq_inv, Set.mem_ofPred_eq, Unitary.coe_star, imJ_star, h1,
        neg_zero, imK_star, h2, and_self, re_star, imI_star, neg_eq_zero, true_or, or_true]

/-- Membership in Pin(2): the unit quaternion lies in ℝ + ℝi or in ℝj + ℝk.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered (property (III)).
Catalogue: ht-def-pin-2-group-2. -/
@[simp] theorem mem_pin2 {q : unitary ℍ[ℝ]} : q ∈ pin2 ↔
    ((q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0) ∨ ((q : ℍ[ℝ]).re = 0 ∧ (q : ℍ[ℝ]).imI = 0) :=
  Iff.rfl

/-- R̃, the sign representation of Pin(2) on ℝ: q acts by re² + (imI)² - (imJ)² - (imK)², which
is 1 on the circle S¹ and -1 on jS¹.
See more: hopkins-lin-shi-xu-10-8, Theorem 1.14, embedded.
Catalogue: ht-def-the-sign-representation-r-of-pin-2. -/
noncomputable def pin2Sign : Representation ℝ pin2 ℝ where
  toFun q := ((q : ℍ[ℝ]).re ^ 2 + (q : ℍ[ℝ]).imI ^ 2 - (q : ℍ[ℝ]).imJ ^ 2 -
    (q : ℍ[ℝ]).imK ^ 2) • 1
  map_one' := by
    simp only [OneMemClass.coe_one, re_one, one_pow, imI_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, imJ_one, sub_zero, imK_one, one_smul]
  map_mul' a b := by
    rw [smul_mul_smul_comm, mul_one]
    congr 1
    rcases mem_pin2.1 a.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_pin2.1 b.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      simp only [Subgroup.coe_mul, Submonoid.coe_mul, re_mul, imI_mul, imJ_mul, imK_mul,
        h1, h2, h3, h4] <;> ring

/-- H, the 4-dimensional representation of Pin(2): left multiplication on ℍ ≅ ℝ⁴.
See more: hopkins-lin-shi-xu-10-8, Theorem 1.14, embedded.
Catalogue: ht-def-the-4-dimensional-pin-2-representation-h. -/
noncomputable def pin2Quaternion : Representation ℝ pin2 ℍ[ℝ] :=
  (Algebra.lmul ℝ ℍ[ℝ]).toRingHom.toMonoidHom.comp ((unitary ℍ[ℝ]).subtype.comp pin2.subtype)

/-- K, the 2-dimensional representation of Pin(2) on ℂ = ℝ ⊕ iℝ. For q = z + wj,
K(q)x = z²x + i·w²·x̄. So e^{iθ} acts by multiplication by e^{2iθ}, and j acts by x ↦ i·x̄,
the reflection in the diagonal. This is the weight-2 representation; the source's own rule
for K is not reproduced here.
See more: Hopkins–Lin–Shi–Xu.
Catalogue: ht-def-the-2-dimensional-real-representation-k-of-pin-2. -/
noncomputable def pin2K : Representation ℝ pin2 ℂ where
  toFun q := ((((q : ℍ[ℝ]).re : ℂ) + ((q : ℍ[ℝ]).imI : ℂ) * I) ^ 2) • LinearMap.id +
    (I * (((q : ℍ[ℝ]).imJ : ℂ) + ((q : ℍ[ℝ]).imK : ℂ) * I) ^ 2) • conjAe.toLinearMap
  map_one' := by
    refine LinearMap.ext fun x => Complex.ext ?_ ?_ <;>
      simp only [OneMemClass.coe_one, re_one, ofReal_one, imI_one, ofReal_zero, zero_mul, add_zero,
        one_smul, imJ_one, imK_one, pow_two, mul_zero, zero_smul, LinearMap.id_coe, id_eq,
        Module.End.one_apply, mul_one]
  map_mul' a b := by
    rcases mem_pin2.1 a.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_pin2.1 b.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      refine LinearMap.ext fun x => Complex.ext ?_ ?_ <;>
      simp only [Subgroup.coe_mul, Submonoid.coe_mul, re_mul, h1, h3, mul_zero, sub_zero, h2, h4,
        ofReal_sub, ofReal_mul, imI_mul, add_zero, ofReal_add, pow_two, imJ_mul, sub_self, zero_mul,
        ofReal_zero, imK_mul, zero_smul, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul,
        mul_re, add_re, sub_re, ofReal_re, ofReal_im, I_re, add_im, mul_im, I_im, mul_one, sub_im,
        zero_add, Module.End.mul_apply, AlgEquiv.toLinearMap_apply, conjAe_coe, one_mul, zero_sub,
        neg_add_rev, conj_re, conj_im, mul_neg, sub_neg_eq_add, ofReal_neg, neg_re, neg_im,
        neg_zero, map_mul, map_add, conj_ofReal, conj_I, neg_mul, neg_neg,
        RingHomCompTriple.comp_apply, RingHom.id_apply, neg_sub] <;> ring

/-- D = [R̃] ∈ RO(Pin(2)).
See more: hopkins-lin-shi-xu-10-8, §6.1, item (II)(a)-(c).
Catalogue: ht-def-generators-d-a-b-of-ro-pin-2. -/
noncomputable def pin2GenD : FDRep.realRepresentationRing pin2 :=
  FDRep.realRepresentationRing.ofRep pin2Sign fun w => by
    have hc : Continuous fun q : pin2 => ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h1 := continuous_re.comp hc
    have h2 := continuous_imI.comp hc
    have h3 := continuous_imJ.comp hc
    have h4 := continuous_imK.comp hc
    simp only [pin2Sign, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
      Module.End.one_apply, smul_eq_mul]
    fun_prop

/-- A = [K] - (1 + D) ∈ RO(Pin(2)).
See more: hopkins-lin-shi-xu-10-8, §6.1, item (II)(a)-(c).
Catalogue: ht-def-generators-d-a-b-of-ro-pin-2. -/
noncomputable def pin2GenA : FDRep.realRepresentationRing pin2 :=
  FDRep.realRepresentationRing.ofRep pin2K (fun x => by
    have hc : Continuous fun q : pin2 => ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h1 := continuous_re.comp hc
    have h2 := continuous_imI.comp hc
    have h3 := continuous_imJ.comp hc
    have h4 := continuous_imK.comp hc
    simp only [pin2K, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply]
    fun_prop) - (1 + pin2GenD)

/-- B = [H] - 2(1 + D) ∈ RO(Pin(2)).
See more: hopkins-lin-shi-xu-10-8, §6.1, item (II)(a)-(c).
Catalogue: ht-def-generators-d-a-b-of-ro-pin-2. -/
noncomputable def pin2GenB : FDRep.realRepresentationRing pin2 :=
  FDRep.realRepresentationRing.ofRep pin2Quaternion (fun w => by
    have hc : Continuous fun q : pin2 => ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
      continuous_subtype_val.comp continuous_subtype_val
    dsimp only [pin2Quaternion, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp,
      MonoidHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
      AlgHom.toRingHom_toMonoidHom, Algebra.coe_lmul_eq_mul, Submonoid.coe_subtype,
      Subgroup.coe_subtype, Function.comp_apply, LinearMap.mul_apply', LinearMap.coe_comp,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    fun_prop) - 2 * (1 + pin2GenD)

end Quaternion
