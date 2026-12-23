import Canon.Algebra.Lie.UniversalEnveloping.Symmetrization
import Canon.Hadic.RibbonElement
import Canon.Lemmas.Hadic.OrdinaryRibbon
import Canon.Lemmas.Hopf.BicharacterRMatrix
import Canon.Lemmas.Hopf.CyclicThreeStar
import Canon.Lemmas.Hopf.IsRibbonOfAntipode
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.SweedlerStar
import Canon.RingTheory.HopfAlgebra.Ribbon.Star
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open TensorProduct Coalgebra HopfAlgebra

section QuasitriangularStar

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [StarRing k] [StarRing H]
  [StarModule k H]

/-- The `*` on `H ⊗ H` is the flipped one: `(a ⊗ b)* = b* ⊗ a*`.
Catalogue: qt-def-hopf-algebra. -/
theorem tensorStar_tmul (a b : H) : tensorStar (a ⊗ₜ[k] b) = star b ⊗ₜ[k] star a := rfl

/-- In a quasitriangular Hopf `*`-algebra, `Δ(ξ) = a ⊗ b` forces `Δ(ξ*) = b* ⊗ a*`.
Catalogue: qt-def-hopf-algebra. -/
theorem HopfAlgebra.IsQuasitriangularStar.comul_star_of_comul_eq {R : H ⊗[k] H}
    (hR : IsQuasitriangularStar R)
    {x a b : H} (h : comul (R := k) x = a ⊗ₜ b) : comul (R := k) (star x) = star b ⊗ₜ star a := by
  rw [hR.comul_star, h]; rfl

/-- The R-matrix of a quasitriangular Hopf `*`-algebra is unitary on both sides: `R R* = 1`.
Catalogue: qt-def-hopf-algebra. -/
theorem HopfAlgebra.IsQuasitriangularStar.mul_tensorStar_self {R : H ⊗[k] H}
    (hR : IsQuasitriangularStar R) :
    R * tensorStar R = 1 := by
  obtain ⟨u, hu⟩ := hR.isQuasitriangular.isUnit
  have h := hR.tensorStar_mul_self
  rw [← hu] at h ⊢
  rw [Units.mul_eq_one_iff_eq_inv] at h
  rw [h, Units.mul_inv]

/-- `(ℂ, 1 ⊗ 1)` with complex conjugation is a quasitriangular Hopf `*`-algebra.
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangularStar_complex_one : IsQuasitriangularStar (1 : ℂ ⊗[ℂ] ℂ) where
  isQuasitriangular :=
    { isUnit := isUnit_one
      comul_op h := by rw [Coalgebra.comm_comul, mul_one, one_mul]
      comul_left := by simp only [map_one, mul_one]
      comul_right := by simp only [map_one, mul_one] }
  counit_star x := by simp
  comul_star x := by
    rw [CommSemiring.comul_apply, CommSemiring.comul_apply, tensorStar_tmul, star_one]
    simpa [smul_eq_mul] using (TensorProduct.smul_tmul (star x) (1 : ℂ) (1 : ℂ)).symm
  antipode_star x := by simp
  tensorStar_mul_self := by
    rw [Algebra.TensorProduct.one_def, tensorStar_tmul, star_one, ← Algebra.TensorProduct.one_def,
      mul_one]

omit [StarRing k] [StarRing H] [StarModule k H] in
/-- Agreement of `IsQuasitriangular` with `Hopf.IsUniversalRMatrix`, the universal R-matrices of
the lemma files, from which the tests below take their R-matrices. -/
private lemma isQuasitriangular_iff_isUniversalRMatrix {R : H ⊗[k] H} :
    IsQuasitriangular R ↔ Hopf.IsUniversalRMatrix k R := by
  constructor
  · intro hR
    refine ⟨hR.isUnit, fun x => (hR.comul_op x).symm, ?_, ?_⟩
    · rw [← Hopf.comulFst_apply]
      exact hR.comul_left
    · rw [← Hopf.comulSnd_apply]
      exact hR.comul_right
  · intro hR
    refine ⟨hR.isUnit, fun x => (hR.mul_comul x).symm, hR.map_comulAlgHom_id, ?_⟩
    have h := hR.comul_snd
    rwa [← Hopf.comulSnd_apply] at h

/-- The unitarity condition in the form of its source, `R* = R⁻¹`: in a quasitriangular Hopf
`*`-algebra the adjoint of the R-matrix for `(ξ ⊗ η)* = η* ⊗ ξ*` is the inverse of `R`.
Catalogue: qt-def-hopf-algebra. -/
theorem HopfAlgebra.IsQuasitriangularStar.tensorStar_eq_inverse {R : H ⊗[k] H}
    (hR : IsQuasitriangularStar R) : tensorStar R = Ring.inverse R := by
  obtain ⟨u, hu⟩ := hR.isQuasitriangular.isUnit
  have h := hR.tensorStar_mul_self
  rw [← hu] at h ⊢
  rw [Ring.inverse_unit, ← Units.mul_eq_one_iff_eq_inv, h]

/-- The definition in the words of its source. A Hopf algebra with a `*` and an element `R` of
`H ⊗ H` is a quasitriangular Hopf `*`-algebra exactly when `(H, R)` is quasitriangular, `ε(ξ*)` is
the conjugate of `ε(ξ)`, `Δ(ξ*) = Δ(ξ)*` and `S(ξ*) = S(ξ)*` for all `ξ`, and `R* = R⁻¹`; here the
`*` of `H ⊗ H` is the `*` of the two factors followed by the flip, `(ξ ⊗ η)* = η* ⊗ ξ*`.
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangularStar_iff {R : H ⊗[k] H} :
    IsQuasitriangularStar R ↔ IsQuasitriangular R ∧
      (∀ x : H, counit (R := k) (star x) = star (counit (R := k) x)) ∧
      (∀ x : H, comul (R := k) (star x) = TensorProduct.comm k H H (star (comul (R := k) x))) ∧
      (∀ x : H, antipode k (star x) = star (antipode k x)) ∧
      TensorProduct.comm k H H (star R) = Ring.inverse R := by
  constructor
  · intro hR
    exact ⟨hR.isQuasitriangular, hR.counit_star, hR.comul_star, hR.antipode_star,
      hR.tensorStar_eq_inverse⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    change TensorProduct.comm k H H (star R) * R = 1
    rw [h5, Ring.inverse_mul_cancel _ h1.isUnit]

/-- On the Hopf algebra `ℂ` the only R-matrix is `1 ⊗ 1`: `(ℂ, R)` is a quasitriangular Hopf
`*`-algebra exactly when `R = 1 ⊗ 1`. So `(ℂ, -(1 ⊗ 1))` fails the notion, by the condition
that `R` is an R-matrix alone: `-(1 ⊗ 1)` is unitary.
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangularStar_complex_iff (R : ℂ ⊗[ℂ] ℂ) : IsQuasitriangularStar R ↔ R = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ isQuasitriangularStar_complex_one⟩
  have h1 := (isQuasitriangular_iff_isUniversalRMatrix.1 h.isQuasitriangular).counitLeft_eq_one
  have h2 : ∀ X : ℂ ⊗[ℂ] ℂ, X = Hopf.counitLeft ℂ ℂ X • (1 : ℂ ⊗[ℂ] ℂ) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Hopf.counitLeft_tmul, CommSemiring.counit_apply, Algebra.TensorProduct.one_def,
        smul_eq_mul, mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]
  rw [h2 R, h1, one_smul]

end QuasitriangularStar

section RibbonStar

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [StarRing k] [StarRing H]
  [StarModule k H]

/-- For `R = 1 ⊗ 1` the Drinfeld element is `1` and `v = 1` is a ribbon `*`-element.
Catalogue: qt-def-ribbon-element. -/
theorem isRibbonStar_one (hR : IsQuasitriangularStar (1 : H ⊗[k] H)) :
    IsRibbonStar (1 : H ⊗[k] H) 1 where
  isQuasitriangularStar := hR
  isRibbon :=
    { isQuasitriangular := hR.isQuasitriangular
      isUnit := isUnit_one
      commute x := Commute.one_left x
      comul_mul := by simp [Algebra.TensorProduct.one_def]
      antipode_eq := HopfAlgebra.antipode_one
      mul_self := by simp [drinfeldElement, Algebra.TensorProduct.one_def]
      counit_eq_one := Bialgebra.counit_one }
  mul_self_eq := by simp [drinfeldElement, Algebra.TensorProduct.one_def]
  counit_eq := Bialgebra.counit_one
  star_mul_self := by simp

/-- On `(ℂ, 1 ⊗ 1)` the only ribbon `*`-element is `v = 1`.
Catalogue: qt-def-ribbon-element. -/
theorem isRibbonStar_complex_one_iff (v : ℂ) : IsRibbonStar (1 : ℂ ⊗[ℂ] ℂ) v ↔ v = 1 := by
  refine ⟨fun h => ?_, fun h => by
    subst h; exact isRibbonStar_one isQuasitriangularStar_complex_one⟩
  have h1 := congrArg (TensorProduct.lid ℂ ℂ) h.isRibbon.comul_mul
  simp only [CommSemiring.comul_apply, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.lid_tmul, smul_eq_mul,
    one_mul] at h1
  exact mul_left_cancel₀ h.isRibbon.isUnit.ne_zero (by rw [mul_one]; exact h1.symm)

/-- A ribbon `*`-element is unitary on both sides: `v v* = 1`.
Catalogue: qt-def-ribbon-element. -/
theorem HopfAlgebra.IsRibbonStar.mul_star_self {R : H ⊗[k] H} {v : H} (h : IsRibbonStar R v) :
    v * star v = 1 := by
  obtain ⟨u, hu⟩ := h.isRibbon.isUnit
  have h1 := h.star_mul_self
  rw [← hu] at h1 ⊢
  rw [Units.mul_eq_one_iff_eq_inv] at h1
  rw [h1, Units.mul_inv]

/-- The identity with `F = 1 ⊗ 1` is a twist equivalence (ordinary `*`-isomorphism).
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem nonempty_starTwistEquiv_refl (R : H ⊗[k] H) (v : H) :
    Nonempty (StarTwistEquiv R v R v) :=
  ⟨{ toAlgEquiv := AlgEquiv.refl
     map_star := fun _ => rfl
     twist := 1
     tensorStar_twist_mul := by
       rw [Algebra.TensorProduct.one_def, tensorStar_tmul, star_one,
         ← Algebra.TensorProduct.one_def, mul_one]
     twist_mul_tensorStar := by
       rw [Algebra.TensorProduct.one_def, tensorStar_tmul, star_one,
         ← Algebra.TensorProduct.one_def, mul_one]
     counit_apply := fun _ => rfl
     antipode_apply := fun _ => rfl
     comul_apply := fun _ => by simp
     map_rMatrix := by
       rw [Algebra.TensorProduct.one_def, TensorProduct.comm_tmul, ← Algebra.TensorProduct.one_def]
       simp
     map_ribbon := rfl }⟩

/-- A non-unitary `F = 2 ⊗ 1` is never the twist of a twist equivalence of `(ℂ, 1 ⊗ 1, 1)`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem HopfAlgebra.StarTwistEquiv.twist_ne_two
    (e : StarTwistEquiv (1 : ℂ ⊗[ℂ] ℂ) 1 (1 : ℂ ⊗[ℂ] ℂ) 1) :
    e.twist ≠ (2 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
  intro h
  have h1 := e.tensorStar_twist_mul
  rw [h, tensorStar_tmul, Algebra.TensorProduct.tmul_mul_tmul] at h1
  have h2 := congrArg (Algebra.TensorProduct.lid ℂ ℂ) h1
  norm_num at h2

omit [StarModule k H] in
/-- The twist `F` of a twist equivalence is unitary on both sides for the flipped `*`: together
with `F*` it is a unit of `H' ⊗ H'`, and the inverse of that unit is `F*`. -/
theorem HopfAlgebra.StarTwistEquiv.inv_twist_unit {H' : Type*} [Ring H'] [HopfAlgebra k H']
    [StarRing H'] [StarModule k H'] {R : H ⊗[k] H} {v : H} {R' : H' ⊗[k] H'} {v' : H'}
    (e : StarTwistEquiv R v R' v') :
    ((Units.mk e.twist (tensorStar e.twist) e.twist_mul_tensorStar
      e.tensorStar_twist_mul)⁻¹ : (H' ⊗[k] H')ˣ).val = tensorStar e.twist :=
  rfl

end RibbonStar

section Agreement

open PowerSeries

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The Drinfeld element `u = ∑ S(r²) r¹` is the Drinfeld element `Hopf.drinfeldElement` of the
library of Hopf algebras. -/
theorem drinfeldElement_eq_hopf (R : H ⊗[k] H) :
    drinfeldElement R = Hopf.drinfeldElement k R := by
  induction R using TensorProduct.induction_on with
  | zero => simp [drinfeldElement, Hopf.drinfeldElement]
  | tmul e f => simp [drinfeldElement, Hopf.drinfeldElement]
  | add x y hx hy =>
    simp only [drinfeldElement, Hopf.drinfeldElement, map_add] at hx hy ⊢
    rw [hx, hy]

/-- The ribbon elements are those of `Hopf.IsRibbonElement`, which lists `v² = u S(u)` and
`ε(v) = 1` among its conditions: for an invertible central `v` with `S(v) = v` and
`Δ(v) R₂₁ R = v ⊗ v` these two follow. -/
theorem isRibbon_iff_isRibbonElement {R : H ⊗[k] H} {v : H} :
    IsRibbon R v ↔ Hopf.IsRibbonElement k R v := by
  constructor
  · intro h
    exact (isQuasitriangular_iff_isUniversalRMatrix.1
      h.isQuasitriangular).isRibbonElement_of_antipode_eq h.isUnit (fun x => (h.commute x).eq)
      h.comul_mul h.antipode_eq
  · intro h
    exact .of_antipode_eq (isQuasitriangular_iff_isUniversalRMatrix.2 h.toIsUniversalRMatrix)
      h.isUnit_ribbon (fun x => h.central x) h.comul_mul h.antipode_eq

variable [StarRing k] [StarRing H] [StarModule k H]

/-- A ribbon `*`-element is a unitary ribbon element, in the sense of `Hopf.IsRibbonElement`, of
a quasitriangular Hopf `*`-algebra. -/
theorem isRibbonStar_iff_isRibbonElement {R : H ⊗[k] H} {v : H} :
    IsRibbonStar R v ↔
      IsQuasitriangularStar R ∧ Hopf.IsRibbonElement k R v ∧ star v * v = 1 := by
  constructor
  · intro h
    exact ⟨h.isQuasitriangularStar, isRibbon_iff_isRibbonElement.1 h.isRibbon, h.star_mul_self⟩
  · rintro ⟨hR, hv, hs⟩
    refine ⟨hR, isRibbon_iff_isRibbonElement.2 hv, ?_, hv.counit_eq, hs⟩
    rw [drinfeldElement_eq_hopf]
    exact hv.sq

/-- Agreement with `Hadic.IsStarRibbonElement`, the ribbon elements of Hopf-∗-algebras that may
be topological. Let `H` be a Hopf `*`-algebra over `k`, regarded as an algebra over `k⟦X⟧` on
which `X` acts as zero, as is the ground ring `k`; its completed tensor square is its tensor
square over `k`. Then `v` is a ribbon `*`-element for `R` exactly when `(H, R)` is a
quasitriangular Hopf `*`-algebra and `v` is a ribbon element of the Hopf-∗-algebra in the sense
of `Hadic.IsStarRibbonElement`, which leaves the conditions on the `*` to its user. -/
theorem isRibbonStar_iff_isStarRibbonElement [Algebra k⟦X⟧ H] [IsScalarTower k k⟦X⟧ H]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H] [Algebra k⟦X⟧ k] [IsScalarTower k k⟦X⟧ k]
    (hX : algebraMap k⟦X⟧ H X = 0) (hk : algebraMap k⟦X⟧ k X = 0) (R : H ⊗[k] H) (v : H) :
    IsRibbonStar R v ↔ IsQuasitriangularStar R ∧
      Hadic.IsStarRibbonElement k (Hadic.ordinaryComul k hX) (Hadic.ordinaryCounit k hX hk)
        (Hadic.ordinaryAntipode k hX) (Hadic.ordinaryTensor k H H R) v := by
  have hbij := Hadic.ordinaryTensor_bijective k hX hX
  rw [isRibbonStar_iff_isRibbonElement, Hopf.isRibbonElement_iff_central]
  constructor
  · rintro ⟨hQ, ⟨hR, hc, hsq, hS, hε, hΔ⟩, hs⟩
    refine ⟨hQ, ⟨⟨(Hadic.isUniversalRMatrix_ordinaryTensor_iff k hX R).2 hR, hc, ?_, hS, hε, ?_⟩,
      hs⟩⟩
    · rw [Hadic.drinfeldElement_ordinaryTensor]
      exact hsq
    · rw [Hadic.ordinaryComul_apply, Hadic.completedTensorComm_ordinaryTensor, ← map_mul,
        ← map_mul, hR.comm_mul_mul_comul, hΔ, Hadic.ordinaryTensor_tmul]
  · rintro ⟨hQ, h⟩
    have hR := (Hadic.isUniversalRMatrix_ordinaryTensor_iff k hX R).1
      h.toIsRibbonElement.toIsUniversalRMatrix
    refine ⟨hQ, ⟨hR, h.central, ?_, h.antipode_eq, h.counit_eq, ?_⟩, h.star_mul_self⟩
    · have h1 := h.sq
      rwa [Hadic.drinfeldElement_ordinaryTensor] at h1
    · rw [← hR.comm_mul_mul_comul]
      apply hbij.1
      rw [map_mul, map_mul, ← Hadic.completedTensorComm_ordinaryTensor,
        Hadic.ordinaryTensor_tmul]
      exact h.comul

end Agreement

section GroupAlgebraStar

open MonoidAlgebra

variable (G : Type*) [CommGroup G]

/-- The `*` of `ℂ[G]`: conjugate the coefficients and invert the group elements.
Catalogue: qt-def-hopf-algebra. -/
noncomputable def groupAlgebraStar : MonoidAlgebra ℂ G →+* MonoidAlgebra ℂ G :=
  (mapDomainRingHom ℂ (invMonoidHom : G →* G)).comp (mapRingHom G (starRingEnd ℂ))

variable {G}

theorem groupAlgebraStar_single (g : G) (c : ℂ) :
    groupAlgebraStar G (single g c) = single g⁻¹ (star c) := by
  simp [groupAlgebraStar, mapDomain_single]

theorem groupAlgebraStar_groupAlgebraStar (x : MonoidAlgebra ℂ G) :
    groupAlgebraStar G (groupAlgebraStar G x) = x := by
  have h : (groupAlgebraStar G).comp (groupAlgebraStar G) = RingHom.id _ :=
    ringHom_ext (fun r => by simp [groupAlgebraStar_single])
      (fun m => by simp [groupAlgebraStar_single])
  exact RingHom.congr_fun h x

/-- `ℂ[G]` is a `*`-ring under `(∑ c_g g)* = ∑ conj(c_g) g⁻¹`. -/
noncomputable local instance groupAlgebraStarRing : StarRing (MonoidAlgebra ℂ G) where
  star := groupAlgebraStar G
  star_involutive := groupAlgebraStar_groupAlgebraStar
  star_mul x y := by
    change groupAlgebraStar G (x * y) = groupAlgebraStar G y * groupAlgebraStar G x
    rw [map_mul, mul_comm]
  star_add := map_add _

theorem groupAlgebra_star_single (g : G) (c : ℂ) : star (single g c) = single g⁻¹ (star c) :=
  groupAlgebraStar_single g c

/-- The `*` of `ℂ[G]` is conjugate-linear. -/
local instance groupAlgebraStarModule : StarModule ℂ (MonoidAlgebra ℂ G) where
  star_smul r x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, star_add, hx, hy, star_add, smul_add]
    | single g c =>
      rw [smul_single', groupAlgebra_star_single, groupAlgebra_star_single, smul_single',
        star_mul']

omit [CommGroup G] in
theorem groupAlgebra_comul_single (g : G) (c : ℂ) :
    comul (R := ℂ) (single g c) = single g 1 ⊗ₜ[ℂ] single g c := by
  rw [comul_single, CommSemiring.comul_apply]; rfl

/-- With the flipped `*` on `ℂ[G] ⊗ ℂ[G]`, `(ℂ[G], 1 ⊗ 1)` is a quasitriangular Hopf `*`-algebra.
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangularStar_groupAlgebra :
    IsQuasitriangularStar (1 : MonoidAlgebra ℂ G ⊗[ℂ] MonoidAlgebra ℂ G) where
  isQuasitriangular :=
    { isUnit := isUnit_one
      comul_op h := by rw [Coalgebra.comm_comul, mul_one, one_mul]
      comul_left := by simp only [map_one, mul_one]
      comul_right := by simp only [map_one, mul_one] }
  counit_star x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | single g c => rw [groupAlgebra_star_single, counit_single, counit_single]; rfl
  comul_star x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [tensorStar]
    | add x y hx hy => simp only [star_add, map_add, hx, hy, tensorStar]
    | single g c =>
      rw [groupAlgebra_star_single, groupAlgebra_comul_single, groupAlgebra_comul_single,
        tensorStar_tmul, groupAlgebra_star_single, groupAlgebra_star_single, star_one]
      rw [show single g⁻¹ (star c) = star c • (single g⁻¹ 1 : MonoidAlgebra ℂ G) by
        rw [smul_single', mul_one]]
      rw [TensorProduct.smul_tmul]
  antipode_star x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | single g c => simp [groupAlgebra_star_single]
  tensorStar_mul_self := by
    rw [Algebra.TensorProduct.one_def, tensorStar_tmul, star_one, ← Algebra.TensorProduct.one_def,
      mul_one]

/-- The group algebra `ℂ[ℤ] = ℂ[T, T⁻¹]`. -/
abbrev LaurentAlgebra := MonoidAlgebra ℂ (Multiplicative ℤ)

/-- The generator `T` of `ℂ[ℤ]`. -/
noncomputable abbrev laurentT : LaurentAlgebra := single (Multiplicative.ofAdd 1) 1

/-- **Inhabitant.** `(ℂ[ℤ], 1 ⊗ 1)` with `(∑ cₙ Tⁿ)* = ∑ conj(cₙ) T⁻ⁿ` is a quasitriangular Hopf
`*`-algebra: the cocommutative (triangular) case of alekseev-grosse-schomerus-i, §3.1.
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangularStar_laurent :
    IsQuasitriangularStar (1 : LaurentAlgebra ⊗[ℂ] LaurentAlgebra) :=
  isQuasitriangularStar_groupAlgebra

/-- `(ℂ[ℤ], 1 ⊗ 1, 1)` is a ribbon Hopf `*`-algebra: for a cocommutative Hopf algebra with
`R = e ⊗ e`, `u = e` and `v = e` is a ribbon element (alekseev-grosse-schomerus-i, §3.1). This is
the degenerate case `v = 1`; the inhabitant is `GroupAlgebraModel.isRibbonStar_gen2`.
Catalogue: qt-def-ribbon-element. -/
theorem isRibbonStar_laurent : IsRibbonStar (1 : LaurentAlgebra ⊗[ℂ] LaurentAlgebra) 1 :=
  isRibbonStar_one isQuasitriangularStar_laurent

theorem tensorStar_laurentT_mul :
    tensorStar (laurentT ⊗ₜ[ℂ] laurentT) * laurentT ⊗ₜ[ℂ] laurentT = 1 := by
  rw [tensorStar_tmul, groupAlgebra_star_single, star_one, Algebra.TensorProduct.tmul_mul_tmul,
    single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def,
    ← Algebra.TensorProduct.one_def]

theorem laurentT_mul_tensorStar :
    laurentT ⊗ₜ[ℂ] laurentT * tensorStar (laurentT ⊗ₜ[ℂ] laurentT) = 1 := by
  rw [mul_comm, tensorStar_laurentT_mul]

/-- The twist equivalence of `(ℂ[ℤ], 1 ⊗ 1, 1)` with itself by the identity and the unitary twist
`F = T ⊗ T` (`F* = T⁻¹ ⊗ T⁻¹ = F⁻¹`, `F₂₁ = F`, and `F` commutes with `Δ(ℂ[ℤ])`), after
alekseev-grosse-schomerus-i, eq. (3.7). This is degenerate (`ι = id`, `v = 1`, `F` central); the
inhabitant is `GroupAlgebraModel.starTwistEquiv_zmod4`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def starTwistEquiv_laurent :
    StarTwistEquiv (1 : LaurentAlgebra ⊗[ℂ] LaurentAlgebra) 1
      (1 : LaurentAlgebra ⊗[ℂ] LaurentAlgebra) 1 where
  toAlgEquiv := AlgEquiv.refl
  map_star _ := rfl
  twist := laurentT ⊗ₜ[ℂ] laurentT
  tensorStar_twist_mul := tensorStar_laurentT_mul
  twist_mul_tensorStar := laurentT_mul_tensorStar
  counit_apply _ := rfl
  antipode_apply _ := rfl
  comul_apply x := by
    rw [AlgEquiv.refl_toAlgHom, Algebra.TensorProduct.map_id, AlgHom.id_apply, mul_comm]; rfl
  map_rMatrix := by
    rw [TensorProduct.comm_tmul, map_one, mul_one, one_mul]
  map_ribbon := rfl

/-- The twist of `starTwistEquiv_laurent` is not `1 ⊗ 1`: it is a genuine twist.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem starTwistEquiv_laurent_twist_ne_one : starTwistEquiv_laurent.twist ≠ 1 := by
  intro h
  have h1 := congrArg (Algebra.TensorProduct.lmul' (S := LaurentAlgebra) ℂ) h
  change laurentT * laurentT = _ at h1
  rw [map_one, single_mul_single, MonoidAlgebra.one_def, mul_one] at h1
  have h2 := congrArg (fun x : LaurentAlgebra => x.coeff 1) h1
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply] at h2
  exact absurd h2 (by decide)

namespace GroupAlgebraModel

/-- For `R = 1 ⊗ 1` on `ℂ[G]` the Drinfeld element is `u = 1`.
Catalogue: qt-def-ribbon-element. -/
theorem drinfeldElement_one_groupAlgebra :
    drinfeldElement (1 : MonoidAlgebra ℂ G ⊗[ℂ] MonoidAlgebra ℂ G) = 1 := by
  simp [drinfeldElement, Algebra.TensorProduct.one_def]

/-- On `ℂ[G]`, `G` commutative, with `R = 1 ⊗ 1`, every `g` with `g² = 1` is a ribbon
`*`-element: `v = g` need not be `1`.
Catalogue: qt-def-ribbon-element. -/
theorem isRibbonStar_gen {g : G} (hg : g * g = 1) :
    IsRibbonStar (1 : MonoidAlgebra ℂ G ⊗[ℂ] MonoidAlgebra ℂ G) (single g 1) where
  isQuasitriangularStar := isQuasitriangularStar_groupAlgebra
  isRibbon :=
    { isQuasitriangular := isQuasitriangularStar_groupAlgebra.isQuasitriangular
      isUnit := IsUnit.of_mul_eq_one (single g 1) (by
        rw [single_mul_single, hg, mul_one, ← MonoidAlgebra.one_def])
      commute := fun x => Commute.all _ x
      comul_mul := by
        rw [groupAlgebra_comul_single, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul,
          ← Algebra.TensorProduct.one_def, mul_one, mul_one]
      antipode_eq := by
        simp [MonoidAlgebra.antipode_single, inv_eq_of_mul_eq_one_left hg]
      mul_self := by
        rw [drinfeldElement_one_groupAlgebra, HopfAlgebra.antipode_one, mul_one, single_mul_single,
          hg, mul_one, ← MonoidAlgebra.one_def]
      counit_eq_one := by simp }
  mul_self_eq := by
    rw [drinfeldElement_one_groupAlgebra, HopfAlgebra.antipode_one, mul_one, single_mul_single,
      hg, mul_one, ← MonoidAlgebra.one_def]
  counit_eq := by simp
  star_mul_self := by
    rw [groupAlgebra_star_single, star_one, single_mul_single, inv_mul_cancel, mul_one,
      ← MonoidAlgebra.one_def]

/-- The generator of `ℤ/2`. -/
abbrev gen2 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

theorem gen2_mul_self : gen2 * gen2 = 1 := by decide

/-- **Inhabitant.** `(ℂ[ℤ/2], 1 ⊗ 1, g)` is a ribbon Hopf `*`-algebra, with the generator `g ≠ 1`
as ribbon element (`u = e`, and `v = e` is not the only ribbon element; alekseev-grosse-schomerus-i,
§3.1, the cocommutative case).
Catalogue: qt-def-ribbon-element. -/
theorem isRibbonStar_gen2 :
    IsRibbonStar (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) ⊗[ℂ]
      MonoidAlgebra ℂ (Multiplicative (ZMod 2))) (single gen2 1) :=
  isRibbonStar_gen gen2_mul_self

/-- The ribbon element of `isRibbonStar_gen2` is not `1`.
Catalogue: qt-def-ribbon-element. -/
theorem gen_ne_one : (single gen2 1 : MonoidAlgebra ℂ (Multiplicative (ZMod 2))) ≠ 1 := by
  rw [MonoidAlgebra.one_def]
  intro h
  have h2 := congrArg (fun x : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) => x.coeff gen2) h
  simp [MonoidAlgebra.coeff_single] at h2

variable (G) in
/-- The inversion `g ↦ g⁻¹` of `ℂ[G]`, an algebra automorphism since `G` is commutative. -/
noncomputable abbrev groupAlgebraInv : MonoidAlgebra ℂ G ≃ₐ[ℂ] MonoidAlgebra ℂ G :=
  domCongr ℂ ℂ (MulEquiv.inv G)

theorem groupAlgebraInv_single (g : G) (c : ℂ) :
    groupAlgebraInv G (single g c) = single g⁻¹ c := by
  simp [groupAlgebraInv]

theorem tensorStar_single_mul (g : G) :
    tensorStar (single g (1 : ℂ) ⊗ₜ[ℂ] single g (1 : ℂ)) * single g 1 ⊗ₜ[ℂ] single g 1 = 1 := by
  rw [tensorStar_tmul, groupAlgebra_star_single, star_one, Algebra.TensorProduct.tmul_mul_tmul,
    single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def,
    ← Algebra.TensorProduct.one_def]

/-- On `ℂ[G]`, `G` commutative, with `R = R' = 1 ⊗ 1` and `v = v' = w` (`w² = 1`), the inversion
`ι : g ↦ g⁻¹` (a Hopf `*`-automorphism) with the unitary twist `F = h ⊗ h` is a twist
equivalence (alekseev-grosse-schomerus-i, eq. (3.7)).
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def starTwistEquivInv (h : G) {w : G} (hw : w * w = 1) :
    StarTwistEquiv (1 : MonoidAlgebra ℂ G ⊗[ℂ] MonoidAlgebra ℂ G) (single w 1)
      (1 : MonoidAlgebra ℂ G ⊗[ℂ] MonoidAlgebra ℂ G) (single w 1) where
  toAlgEquiv := groupAlgebraInv G
  map_star x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | single g c =>
      rw [groupAlgebra_star_single, groupAlgebraInv_single, groupAlgebraInv_single,
        groupAlgebra_star_single]
  twist := single h 1 ⊗ₜ[ℂ] single h 1
  tensorStar_twist_mul := tensorStar_single_mul h
  twist_mul_tensorStar := by rw [mul_comm, tensorStar_single_mul]
  counit_apply x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | single g c => rw [groupAlgebraInv_single, counit_single, counit_single]
  antipode_apply x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | single g c => simp
  comul_apply x := by
    rw [mul_comm]
    congr 1
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | single g c =>
      rw [groupAlgebra_comul_single, groupAlgebraInv_single, groupAlgebra_comul_single]
      simp
  map_rMatrix := by
    rw [TensorProduct.comm_tmul, map_one, mul_one, one_mul]
  map_ribbon := by rw [groupAlgebraInv_single, inv_eq_of_mul_eq_one_left hw]

/-- The generator of `ℤ/4`. -/
abbrev gen4 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1

theorem gen4_sq_mul_self : gen4 * gen4 * (gen4 * gen4) = 1 := by decide

/-- `(ℂ[ℤ/4], 1 ⊗ 1, g²)` is a ribbon Hopf `*`-algebra, with `g² ≠ 1` as ribbon element.
Catalogue: qt-def-ribbon-element. -/
theorem isRibbonStar_zmod4 :
    IsRibbonStar (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 4)) ⊗[ℂ]
      MonoidAlgebra ℂ (Multiplicative (ZMod 4))) (single (gen4 * gen4) 1) :=
  isRibbonStar_gen gen4_sq_mul_self

/-- The ribbon element `g²` of `ℂ[ℤ/4]` is not `1`.
Catalogue: qt-def-ribbon-element. -/
theorem single_gen4_sq_ne_one :
    (single (gen4 * gen4) 1 : MonoidAlgebra ℂ (Multiplicative (ZMod 4))) ≠ 1 := by
  rw [MonoidAlgebra.one_def]
  intro h
  have h2 := congrArg (fun x : MonoidAlgebra ℂ (Multiplicative (ZMod 4)) =>
    x.coeff (gen4 * gen4)) h
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply] at h2
  exact absurd h2 (by decide)

/-- **Inhabitant.** The twist equivalence of `(ℂ[ℤ/4], 1 ⊗ 1, g²)` with itself by the inversion
Hopf `*`-automorphism `ι : g ↦ g⁻¹` (`ι(g²) = g²`) and the unitary twist `F = g ⊗ g`
(`F* = g⁻¹ ⊗ g⁻¹ = F⁻¹`, `F₂₁ = F`), after alekseev-grosse-schomerus-i, eq. (3.7).
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def starTwistEquiv_zmod4 :
    StarTwistEquiv (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 4)) ⊗[ℂ]
        MonoidAlgebra ℂ (Multiplicative (ZMod 4))) (single (gen4 * gen4) 1)
      (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 4)) ⊗[ℂ]
        MonoidAlgebra ℂ (Multiplicative (ZMod 4))) (single (gen4 * gen4) 1) :=
  starTwistEquivInv gen4 gen4_sq_mul_self

/-- The `*`-isomorphism `ι` of `starTwistEquiv_zmod4` is not the identity: `ι(g) = g⁻¹ ≠ g`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem starTwistEquiv_zmod4_ne_refl : starTwistEquiv_zmod4.toAlgEquiv ≠ AlgEquiv.refl := by
  intro h
  have h1 := congrArg (fun e : MonoidAlgebra ℂ (Multiplicative (ZMod 4)) ≃ₐ[ℂ] _ =>
    (e (single gen4 1)).coeff gen4) h
  simp [starTwistEquiv_zmod4, starTwistEquivInv, MonoidAlgebra.coeff_single,
    Finsupp.single_apply] at h1
  exact absurd h1 (by decide)

end GroupAlgebraModel

end GroupAlgebraStar

section CyclicThreeStar

open MonoidAlgebra Hopf.CyclicThree

attribute [local instance] Hopf.CyclicThree.starRing Hopf.CyclicThree.starModule

/-- A quasitriangular Hopf `*`-algebra whose R-matrix is not its own inverse: the group algebra
of `ℤ/3` over `ℂ` with `(∑ c_a g^a)* = ∑ conj(c_a) g^(-a)` and `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, for a
root `ζ` of `X² + X + 1` whose conjugate is `ζ²` (a primitive cube root of unity).
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangularStar_cyclicThree {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hs : star ζ = ζ ^ 2) : IsQuasitriangularStar (rMatrix ℂ ζ (gen ℂ)) where
  isQuasitriangular := isQuasitriangular_iff_isUniversalRMatrix.2
    (isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen ℂ) (gen_pow_three ℂ))
  counit_star := Hopf.CyclicThree.counit_star ℂ
  comul_star := Hopf.CyclicThree.comul_star ℂ
  antipode_star x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | single g c => simp [Hopf.CyclicThree.star_single]
  tensorStar_mul_self := comm_star_rMatrix_mul_rMatrix hζ hs

/-- In the model of `ℤ/3` the square of the R-matrix is not `1 ⊗ 1`.
Catalogue: qt-def-hopf-algebra. -/
theorem cyclicThree_rMatrix_mul_self_ne_one {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    rMatrix ℂ ζ (gen ℂ) * rMatrix ℂ ζ (gen ℂ) ≠ 1 := by
  intro h
  refine comm_rMatrix_mul_rMatrix_mul_self_ne_one (k := ℂ) hζ ?_
  rw [comm_rMatrix, h, mul_one]

/-- In the model of `ℤ/3` the adjoint `R*` of the R-matrix is not `R`: it is the inverse of `R`,
and `R² ≠ 1 ⊗ 1`. So the unitarity condition `R* = R⁻¹` differs there from `R* = R`.
Catalogue: qt-def-hopf-algebra. -/
theorem cyclicThree_tensorStar_rMatrix_ne {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hs : star ζ = ζ ^ 2) : tensorStar (rMatrix ℂ ζ (gen ℂ)) ≠ rMatrix ℂ ζ (gen ℂ) := by
  intro h
  have h2 := (isQuasitriangularStar_cyclicThree hζ hs).tensorStar_mul_self
  rw [h] at h2
  exact cyclicThree_rMatrix_mul_self_ne_one hζ h2

/-- The model of `ℤ/3` exists: `ζ = -½ + (√3/2) i` is such a root. So there is a quasitriangular
Hopf `*`-algebra over `ℂ` in which `R* ≠ R` and `R² ≠ 1 ⊗ 1`.
Catalogue: qt-def-hopf-algebra. -/
theorem exists_isQuasitriangularStar_tensorStar_ne :
    ∃ ζ : ℂ, IsQuasitriangularStar (rMatrix ℂ ζ (gen ℂ)) ∧
      tensorStar (rMatrix ℂ ζ (gen ℂ)) ≠ rMatrix ℂ ζ (gen ℂ) ∧
      rMatrix ℂ ζ (gen ℂ) * rMatrix ℂ ζ (gen ℂ) ≠ 1 := by
  obtain ⟨ζ, hζ, hs⟩ := exists_complex_root
  exact ⟨ζ, isQuasitriangularStar_cyclicThree hζ hs, cyclicThree_tensorStar_rMatrix_ne hζ hs,
    cyclicThree_rMatrix_mul_self_ne_one hζ⟩

end CyclicThreeStar

namespace BicharacterModel

open TensorProduct Coalgebra HopfAlgebra Hadic.FunctionMonoid

/-- The Hopf algebra of complex functions on a finite group `G`, the dual of the group algebra:
`Δ f = ∑ f(xy) δ_x ⊗ δ_y`, `ε f = f(1)` and `S f = (x ↦ f(x⁻¹))`
(`Hadic.FunctionMonoid.comul_apply`, `Hadic.FunctionMonoid.antipode_apply`). With the pointwise
conjugation of Mathlib it is a Hopf `*`-algebra; for commutative `G` it is the group algebra of the
dual group with `χ* = χ⁻¹`. -/
noncomputable local instance functionHopfAlgebra {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] : HopfAlgebra ℂ (G → ℂ) :=
  Hadic.FunctionMonoid.hopfAlgebra ℂ G

/-- The primitive cube root of unity `ω = (-1 + i√3)/2 = e^{2πi/3}`. -/
noncomputable def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The element `R = ∑ ω^{xy} δ_x ⊗ δ_y` of the tensor square of the functions on `ℤ/3`: the
R-matrix of the nondegenerate bicharacter `(x, y) ↦ ω^{xy}`. -/
noncomputable def rCyclicThree :
    (Multiplicative (ZMod 3) → ℂ) ⊗[ℂ] (Multiplicative (ZMod 3) → ℂ) :=
  ∑ x : Multiplicative (ZMod 3), ∑ y : Multiplicative (ZMod 3),
    omega ^ (Multiplicative.toAdd x * Multiplicative.toAdd y).val •
      ((Pi.single x 1 : Multiplicative (ZMod 3) → ℂ) ⊗ₜ[ℂ]
        (Pi.single y 1 : Multiplicative (ZMod 3) → ℂ))

/-- The function `v(a) = ω^{-a²}` on `ℤ/3`: `v(0) = 1` and `v(1) = v(2) = ω² = ω⁻¹`. -/
noncomputable def vCyclicThree (a : Multiplicative (ZMod 3)) : ℂ :=
  omega ^ (Multiplicative.toAdd a * Multiplicative.toAdd a⁻¹).val

/-- The element `∑ ω^{ad} δ_{(a,b)} ⊗ δ_{(c,d)}` of the tensor square of the functions on
`ℤ/3 × ℤ/3`: the R-matrix of the bicharacter `((a, b), (c, d)) ↦ ω^{ad}`, which is not
symmetric. -/
noncomputable def rSkew :
    (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → ℂ) ⊗[ℂ]
      (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → ℂ) :=
  ∑ p : Multiplicative (ZMod 3) × Multiplicative (ZMod 3),
    ∑ q : Multiplicative (ZMod 3) × Multiplicative (ZMod 3),
      omega ^ (Multiplicative.toAdd p.1 * Multiplicative.toAdd q.2).val •
        ((Pi.single p 1 : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → ℂ) ⊗ₜ[ℂ]
          (Pi.single q 1 : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → ℂ))

/-- The function `v(a, b) = ω^{-ab}` on `ℤ/3 × ℤ/3`. -/
noncomputable def vSkew (p : Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) : ℂ :=
  omega ^ (Multiplicative.toAdd p.1 * Multiplicative.toAdd p⁻¹.2).val

/-- For the pointwise conjugation of the functions on `G`, the flipped `*` of the source sends a
function `t` of two variables to `(x, y) ↦ conj t(y, x)`. -/
theorem eval₂_tensorStar {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (t : (G → ℂ) ⊗[ℂ] (G → ℂ)) (x y : G) :
    eval₂ ℂ x y (tensorStar t) = star (eval₂ ℂ y x t) :=
  eval₂_comm_star t x y

/-- **A family of examples and of non-examples.** Let `G` be a finite commutative group, `A` the
Hopf `*`-algebra of functions on `G` with pointwise conjugation, and `χ` a bicharacter of `G`
with values of absolute value `1`, so that `R = ∑ χ(x, y) δ_x ⊗ δ_y` is an R-matrix of `A`. Then
`(A, R)` is a quasitriangular Hopf `*`-algebra exactly when `χ` is symmetric: the flipped
`R* = ∑ conj χ(y, x) δ_x ⊗ δ_y` is `R⁻¹ = ∑ conj χ(x, y) δ_x ⊗ δ_y` iff `χ(y, x) = χ(x, y)`. -/
theorem isQuasitriangularStar_sum_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {χ : G → G → ℂ} (hunit : ∀ x y, star (χ x y) * χ x y = 1)
    (hl : ∀ x y z, χ (x * y) z = χ x z * χ y z) (hr : ∀ x y z, χ x (y * z) = χ x y * χ x z) :
    IsQuasitriangularStar (∑ x : G, ∑ y : G,
        χ x y • ((Pi.single x 1 : G → ℂ) ⊗ₜ[ℂ] (Pi.single y 1 : G → ℂ))) ↔
      ∀ x y, χ x y = χ y x := by
  change IsQuasitriangularStar (ofFun₂ χ) ↔ _
  constructor
  · intro h x y
    have h1 := congrArg (eval₂ ℂ x y) h.tensorStar_mul_self
    rw [map_mul, eval₂_tensorStar, eval₂_ofFun₂, eval₂_ofFun₂, map_one] at h1
    linear_combination χ y x * h1 - χ x y * hunit y x
  · intro hsymm
    exact
      { isQuasitriangular := isQuasitriangular_ofFun₂ (χ' := fun x y => star (χ x y))
          (fun x y => by rw [mul_comm]; exact hunit x y) hl hr
        counit_star := fun x => rfl
        comul_star := fun x => ext_eval₂ fun a b => by
          rw [eval₂_tensorStar, eval₂_comul, eval₂_comul, Pi.star_apply, mul_comm]
        antipode_star := fun x => rfl
        tensorStar_mul_self := ext_eval₂ fun x y => by
          rw [map_mul, eval₂_tensorStar, eval₂_ofFun₂, eval₂_ofFun₂, map_one, hsymm y x]
          exact hunit x y }

theorem rCyclicThree_eq : rCyclicThree = ofFun₂ cyclicThreeChar := rfl

theorem rSkew_eq : rSkew = ofFun₂ fun p q : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) =>
    cyclicThreeChar p.1 q.2 := rfl

/-- **Example with `R* = R⁻¹ ≠ R`.** The functions on `ℤ/3` with pointwise conjugation and the
R-matrix `R = ∑ ω^{xy} δ_x ⊗ δ_y` form a quasitriangular Hopf `*`-algebra in which the R-matrix is
unitary without being self-adjoint (at `(1, 1)` the values of `R*` and `R` are `conj ω` and `ω`),
and `R² ≠ 1`: the clause `R* = R⁻¹` is told apart from `R* = R`. -/
theorem isQuasitriangularStar_rCyclicThree :
    IsQuasitriangularStar rCyclicThree ∧ tensorStar rCyclicThree ≠ rCyclicThree ∧
      rCyclicThree * rCyclicThree ≠ 1 := by
  refine ⟨(isQuasitriangularStar_sum_iff star_cyclicThreeChar_mul cyclicThreeChar_mul_left
    cyclicThreeChar_mul_right).mpr cyclicThreeChar_comm, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (eval₂ ℂ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) h
    rw [eval₂_tensorStar, rCyclicThree_eq, eval₂_ofFun₂, cyclicThreeChar_ofAdd_one] at h1
    exact star_cubeRoot_ne h1
  · have h1 := congrArg (eval₂ ℂ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) h
    rw [map_mul, rCyclicThree_eq, eval₂_ofFun₂, cyclicThreeChar_ofAdd_one, map_one, ← pow_two,
      ← star_cubeRoot] at h1
    apply star_cubeRoot_ne
    rw [h1, ← star_star cubeRoot, h1, star_one]

theorem star_skew_mul (p q : Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) :
    star (cyclicThreeChar p.1 q.2) * cyclicThreeChar p.1 q.2 = 1 :=
  star_cyclicThreeChar_mul p.1 q.2

theorem skew_mul_left (p q r : Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) :
    cyclicThreeChar (p * q).1 r.2 = cyclicThreeChar p.1 r.2 * cyclicThreeChar q.1 r.2 :=
  cyclicThreeChar_mul_left p.1 q.1 r.2

theorem skew_mul_right (p q r : Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) :
    cyclicThreeChar p.1 (q * r).2 = cyclicThreeChar p.1 q.2 * cyclicThreeChar p.1 r.2 :=
  cyclicThreeChar_mul_right p.1 q.2 r.2

/-- **Non-example: an R-matrix that is not unitary.** On the functions on `ℤ/3 × ℤ/3` with
pointwise conjugation, the element `R = ∑ ω^{ad} δ_{(a,b)} ⊗ δ_{(c,d)}` is an R-matrix, and
conditions (i)-(iii) hold as for every function algebra, but `(A, R)` is not a quasitriangular
Hopf `*`-algebra: the bicharacter is not symmetric, so `R* ≠ R⁻¹`. -/
theorem not_isQuasitriangularStar_rSkew :
    IsQuasitriangular rSkew ∧ ¬ IsQuasitriangularStar rSkew := by
  refine ⟨isQuasitriangular_ofFun₂ (χ' := fun p q => star (cyclicThreeChar p.1 q.2))
    (fun p q => by rw [mul_comm]; exact star_skew_mul p q) skew_mul_left skew_mul_right,
    fun h => ?_⟩
  have h1 := (isQuasitriangularStar_sum_iff star_skew_mul skew_mul_left skew_mul_right).mp h
    (Multiplicative.ofAdd 1, 1) (1, Multiplicative.ofAdd 1)
  rw [cyclicThreeChar_ofAdd_one] at h1
  apply star_cubeRoot_ne
  rw [h1]
  simp [cyclicThreeChar]

/-- **Non-example: a unitary element that is not an R-matrix.** On the functions on `ℤ/3` the
multiple `ω R` of the R-matrix `R = ∑ ω^{xy} δ_x ⊗ δ_y` is still unitary, `(ω R)* = (ω R)⁻¹`, and
(i)-(iii) hold, but `(A, ω R)` is not a quasitriangular Hopf `*`-algebra: `ω R` is not an
R-matrix (`(Δ ⊗ id)(ω R)` is `ω R₁₃ R₂₃`, not `ω² R₁₃ R₂₃`). -/
theorem not_isQuasitriangularStar_omega_smul :
    tensorStar (omega • rCyclicThree) * (omega • rCyclicThree) = 1 ∧
      ¬ IsQuasitriangularStar (omega • rCyclicThree) := by
  refine ⟨ext_eval₂ fun x y => ?_, fun h => ?_⟩
  · rw [map_mul, eval₂_tensorStar, map_smul, map_smul, rCyclicThree_eq, eval₂_ofFun₂,
      eval₂_ofFun₂, map_one, smul_eq_mul, smul_eq_mul, star_mul', cyclicThreeChar_comm y x]
    change star cubeRoot * star (cyclicThreeChar x y) * (cubeRoot * cyclicThreeChar x y) = 1
    linear_combination star (cyclicThreeChar x y) * cyclicThreeChar x y * star_cubeRoot_mul +
      star_cyclicThreeChar_mul x y
  · have h1 := congrArg (eval₃ ℂ 1 1 1) h.isQuasitriangular.comul_left
    rw [map_mul, eval₃_map_comul, eval₃_map_includeLeft, eval₃_map_includeRight, map_smul,
      map_smul, rCyclicThree_eq, eval₂_ofFun₂, eval₂_ofFun₂, mul_one,
      show cyclicThreeChar 1 1 = 1 by simp [cyclicThreeChar], smul_eq_mul, mul_one] at h1
    apply star_cubeRoot_ne
    rw [star_cubeRoot, pow_two]
    exact h1.symm

/-- **A family of ribbon Hopf `*`-algebras.** For a symmetric bicharacter `χ` with values of
absolute value `1` on a finite commutative group, the function `v(a) = χ(a, a⁻¹)` is a ribbon
`*`-element for `R = ∑ χ(x, y) δ_x ⊗ δ_y`. (It is the Drinfeld element of `R`, by
`Hadic.FunctionMonoid.drinfeldElement_ofFun₂`.) -/
theorem isRibbonStar_sum {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {χ : G → G → ℂ} (hunit : ∀ x y, star (χ x y) * χ x y = 1)
    (hl : ∀ x y z, χ (x * y) z = χ x z * χ y z) (hr : ∀ x y z, χ x (y * z) = χ x y * χ x z)
    (hsymm : ∀ x y, χ x y = χ y x) :
    IsRibbonStar (∑ x : G, ∑ y : G,
        χ x y • ((Pi.single x 1 : G → ℂ) ⊗ₜ[ℂ] (Pi.single y 1 : G → ℂ))) (fun a => χ a a⁻¹) := by
  change IsRibbonStar (ofFun₂ χ) (fun a => χ a a⁻¹)
  have hinv : ∀ x y, χ x y * star (χ x y) = 1 := fun x y => by rw [mul_comm]; exact hunit x y
  have hrib := isRibbon_ofFun₂ (χ' := fun x y => star (χ x y)) hinv hl hr
  exact
    { isQuasitriangularStar := (isQuasitriangularStar_sum_iff hunit hl hr).mpr hsymm
      isRibbon := hrib
      mul_self_eq := by rw [drinfeldElement_ofFun₂, hrib.antipode_eq]
      counit_eq := by
        change χ 1 1⁻¹ = 1
        have h := mul_inv_right_eq_one (χ' := fun x y => star (χ x y)) hinv hr 1 1
        rw [inv_one] at h ⊢
        rw [← h, ← hl, mul_one]
      star_mul_self := funext fun a => hunit a a⁻¹ }

theorem vCyclicThree_apply (a : Multiplicative (ZMod 3)) :
    vCyclicThree a = cyclicThreeChar a a⁻¹ := rfl

/-- **Example with `v* = v⁻¹ ≠ v`.** On the functions on `ℤ/3` with `R = ∑ ω^{xy} δ_x ⊗ δ_y`, the
function `v(a) = ω^{-a²}` is a ribbon `*`-element, it is the Drinfeld element `u = ∑ S(r²) r¹` of
`R`, and it is unitary without being self-adjoint (`v(1) = ω²` and `v*(1) = ω`): the clause
`v* = v⁻¹` is told apart from `v* = v`. -/
theorem isRibbonStar_rCyclicThree :
    IsRibbonStar rCyclicThree vCyclicThree ∧ star vCyclicThree ≠ vCyclicThree ∧
      drinfeldElement rCyclicThree = vCyclicThree := by
  refine ⟨isRibbonStar_sum star_cyclicThreeChar_mul cyclicThreeChar_mul_left
    cyclicThreeChar_mul_right cyclicThreeChar_comm, fun h => ?_, ?_⟩
  · have h1 := congrFun h (Multiplicative.ofAdd 1)
    rw [Pi.star_apply, vCyclicThree_apply, cyclicThreeChar_ofAdd_one_inv] at h1
    exact star_cubeRoot_sq_ne h1
  · rw [rCyclicThree_eq, drinfeldElement_ofFun₂]
    rfl

/-- **Non-example: the inverse of the ribbon element.** For `R = ∑ ω^{xy} δ_x ⊗ δ_y` on `ℤ/3` the
inverse `v⁻¹ = v*` of the ribbon `*`-element `v` of `isRibbonStar_rCyclicThree` is not a ribbon
`*`-element: `v⁻² ≠ u S(u) = v²` (at `1` the two sides are `ω²` and `ω`). -/
theorem not_isRibbonStar_rCyclicThree_star : ¬ IsRibbonStar rCyclicThree (star vCyclicThree) := by
  intro h
  have h1 := congrFun (h.mul_self_eq.trans isRibbonStar_rCyclicThree.1.mul_self_eq.symm)
    (Multiplicative.ofAdd 1)
  rw [Pi.mul_apply, Pi.mul_apply, Pi.star_apply, vCyclicThree_apply, cyclicThreeChar_ofAdd_one_inv,
    ← star_cubeRoot, star_star, ← pow_two, ← pow_two, star_cubeRoot, ← pow_mul] at h1
  -- h1 : cubeRoot ^ 2 = cubeRoot ^ (2 * 2)
  apply star_cubeRoot_ne
  rw [star_cubeRoot, h1, show 2 * 2 = 3 + 1 from rfl, pow_add, cubeRoot_pow_three, one_mul, pow_one]

theorem vSkew_apply (p : Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) :
    vSkew p = cyclicThreeChar p.1 p⁻¹.2 := rfl

/-- **Non-example: the R-matrix must be unitary.** On the functions on `ℤ/3 × ℤ/3` the function
`v(a, b) = ω^{-ab}` is the Drinfeld element of the R-matrix `R = ∑ ω^{ad} δ_{(a,b)} ⊗ δ_{(c,d)}`
and a ribbon element for it, and `v* = v⁻¹`; but `R` is not unitary, so `v` is not a ribbon
`*`-element of the Hopf `*`-algebra of functions (the Hopf structure `functionHopfAlgebra` with the
pointwise conjugation): the standing assumption of the `*`-case is part of the notion. -/
theorem not_isRibbonStar_rSkew :
    IsRibbon rSkew vSkew ∧ drinfeldElement rSkew = vSkew ∧ star vSkew * vSkew = 1 ∧
      ¬ @IsRibbonStar ℂ (Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → ℂ) _ _
        functionHopfAlgebra _ _ _ rSkew vSkew :=
  ⟨isRibbon_ofFun₂ (χ' := fun p q => star (cyclicThreeChar p.1 q.2))
    (fun p q => by rw [mul_comm]; exact star_skew_mul p q) skew_mul_left skew_mul_right,
    rSkew_eq ▸ drinfeldElement_ofFun₂ _,
    funext fun p => star_skew_mul p p⁻¹,
    fun h => not_isQuasitriangularStar_rSkew.2 h.isQuasitriangularStar⟩

/-- The group `ℤ/4 × ℤ/4`. -/
abbrev FlipGroup : Type := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)

/-- The complex functions on `ℤ/4 × ℤ/4` as a type of its own: it carries the `*`-structure
`f*(a, b) = conj f(b, a)`, the conjugation composed with the exchange of the two variables, in
place of the pointwise conjugation. -/
def FlipFun : Type := FlipGroup → ℂ

noncomputable instance : CommRing FlipFun := inferInstanceAs (CommRing (FlipGroup → ℂ))

/-- The Hopf algebra of functions on `ℤ/4 × ℤ/4`: `Δ f = ∑ f(xy) δ_x ⊗ δ_y`, `ε f = f(1)` and
`S f = (x ↦ f(x⁻¹))`. -/
noncomputable instance : HopfAlgebra ℂ FlipFun := Hadic.FunctionMonoid.hopfAlgebra ℂ FlipGroup

/-- The `*`-structure `f*(a, b) = conj f(b, a)` on the functions on `ℤ/4 × ℤ/4`. -/
noncomputable instance : StarRing FlipFun where
  star f := fun p => star (f p.swap)
  star_involutive f := funext fun p => by simp
  star_mul f g := funext fun p => star_mul' (f p.swap) (g p.swap) ▸ mul_comm _ _
  star_add f g := funext fun p => star_add (f p.swap) (g p.swap)

instance : StarModule ℂ FlipFun where
  star_smul c f := funext fun p => star_mul' c (f p.swap)

theorem star_flipFun_apply (f : FlipFun) (p : FlipGroup) : star f p = star (f p.swap) := rfl

/-- The element `R = ∑ i^{ac+bd} δ_{(a,b)} ⊗ δ_{(c,d)}` of the tensor square of the functions on
`ℤ/4 × ℤ/4`: the R-matrix of the symmetric bicharacter `((a, b), (c, d)) ↦ i^{ac+bd}`. -/
noncomputable def rFlip : FlipFun ⊗[ℂ] FlipFun :=
  ∑ p : FlipGroup, ∑ q : FlipGroup,
    (Complex.I ^ (Multiplicative.toAdd p.1 * Multiplicative.toAdd q.1).val *
      Complex.I ^ (Multiplicative.toAdd p.2 * Multiplicative.toAdd q.2).val) •
        ((Pi.single p 1 : FlipFun) ⊗ₜ[ℂ] (Pi.single q 1 : FlipFun))

/-- The function `v(a, b) = i^{a² - b²}` on `ℤ/4 × ℤ/4`. -/
noncomputable def vFlip : FlipFun := fun p =>
  Complex.I ^ (Multiplicative.toAdd p.1 * Multiplicative.toAdd p.1).val *
    Complex.I ^ (Multiplicative.toAdd p.2⁻¹ * Multiplicative.toAdd p.2).val

/-- The bicharacter `((a, b), (c, d)) ↦ i^{ac+bd}` of `ℤ/4 × ℤ/4`. -/
noncomputable def flipChar (p q : FlipGroup) : ℂ :=
  cyclicFourChar p.1 q.1 * cyclicFourChar p.2 q.2

theorem rFlip_eq : rFlip = ofFun₂ flipChar := rfl

theorem star_flipChar_mul (p q : FlipGroup) : star (flipChar p q) * flipChar p q = 1 := by
  rw [flipChar, star_mul']
  linear_combination star (cyclicFourChar p.2 q.2) * cyclicFourChar p.2 q.2 *
    star_cyclicFourChar_mul p.1 q.1 + star_cyclicFourChar_mul p.2 q.2

theorem flipChar_mul_left (p q r : FlipGroup) :
    flipChar (p * q) r = flipChar p r * flipChar q r := by
  rw [flipChar, flipChar, flipChar, Prod.fst_mul, Prod.snd_mul, cyclicFourChar_mul_left,
    cyclicFourChar_mul_left]
  ring

theorem flipChar_mul_right (p q r : FlipGroup) :
    flipChar p (q * r) = flipChar p q * flipChar p r := by
  rw [flipChar, flipChar, flipChar, Prod.fst_mul, Prod.snd_mul, cyclicFourChar_mul_right,
    cyclicFourChar_mul_right]
  ring

theorem flipChar_swap (p q : FlipGroup) : flipChar q.swap p.swap = flipChar p q := by
  rw [flipChar, flipChar, Prod.fst_swap, Prod.snd_swap, Prod.fst_swap, Prod.snd_swap,
    cyclicFourChar_comm q.2, cyclicFourChar_comm q.1, mul_comm]

/-- The value at a pair `(p, q)` of an element of the tensor square of `FlipFun`, seen as a
function of two variables in `ℤ/4 × ℤ/4`. -/
noncomputable def flipEval (p q : FlipGroup) : FlipFun ⊗[ℂ] FlipFun →ₐ[ℂ] ℂ := eval₂ ℂ p q

theorem flipEval_ext {s t : FlipFun ⊗[ℂ] FlipFun} (h : ∀ p q, flipEval p q s = flipEval p q t) :
    s = t :=
  ext_eval₂ h

theorem flipEval_tmul (a b : FlipFun) (p q : FlipGroup) :
    flipEval p q (a ⊗ₜ[ℂ] b) = a p * b q :=
  eval₂_tmul a b p q

theorem flipEval_rFlip (p q : FlipGroup) : flipEval p q rFlip = flipChar p q :=
  eval₂_ofFun₂ flipChar p q

theorem flipEval_comul (f : FlipFun) (p q : FlipGroup) :
    flipEval p q (comul (R := ℂ) f) = f (p * q) :=
  eval₂_comul f p q

/-- For the `*` of `FlipFun`, the flipped `*` of the source sends a function `t` of two variables
in `ℤ/4 × ℤ/4` to `(p, q) ↦ conj t(q', p')`, where `'` exchanges the two coordinates. -/
theorem flipEval_tensorStar (t : FlipFun ⊗[ℂ] FlipFun) (p q : FlipGroup) :
    flipEval p q (tensorStar t) = star (flipEval q.swap p.swap t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [tensorStar, star_zero, map_zero, map_zero, map_zero, star_zero]
  | tmul a b =>
    rw [tensorStar, TensorProduct.star_tmul, TensorProduct.comm_tmul, flipEval_tmul,
      flipEval_tmul, star_mul', star_flipFun_apply, star_flipFun_apply, mul_comm]
  | add s t hs ht =>
    rw [map_add, star_add, ← hs, ← ht, tensorStar, tensorStar, tensorStar, star_add, map_add,
      map_add]

/-- **A quasitriangular Hopf `*`-algebra with another `*`.** The functions on `ℤ/4 × ℤ/4` with
`f*(a, b) = conj f(b, a)` and `R = ∑ i^{ac+bd} δ_{(a,b)} ⊗ δ_{(c,d)}`. -/
theorem isQuasitriangularStar_rFlip : IsQuasitriangularStar rFlip where
  isQuasitriangular := isQuasitriangular_ofFun₂ (χ' := fun p q => star (flipChar p q))
    (fun p q => by rw [mul_comm]; exact star_flipChar_mul p q) flipChar_mul_left flipChar_mul_right
  counit_star := fun x => rfl
  comul_star := fun x => flipEval_ext fun p q => by
    rw [flipEval_tensorStar, flipEval_comul, flipEval_comul, star_flipFun_apply, Prod.swap_mul,
      mul_comm]
  antipode_star := fun x => rfl
  tensorStar_mul_self := flipEval_ext fun p q => by
    rw [map_mul, flipEval_tensorStar, flipEval_rFlip, flipEval_rFlip, flipChar_swap, map_one]
    exact star_flipChar_mul p q

/-- The function `v` is the product of the Drinfeld element `u(a, b) = i^{-a²-b²}` of `R` and the
character `(a, b) ↦ i^{2a²} = (-1)^a` of `ℤ/4 × ℤ/4`. -/
theorem vFlip_eq : vFlip = fun p => flipChar p p⁻¹ * cyclicFourChar p.1 p.1 ^ 2 := by
  funext p
  have h1 := mul_inv_right_eq_one (χ' := fun x y => star (cyclicFourChar x y))
    (fun x y => by rw [mul_comm]; exact star_cyclicFourChar_mul x y) cyclicFourChar_mul_right
    p.1 p.1
  change cyclicFourChar p.1 p.1 * cyclicFourChar p.2⁻¹ p.2 =
    cyclicFourChar p.1 p.1⁻¹ * cyclicFourChar p.2 p.2⁻¹ * cyclicFourChar p.1 p.1 ^ 2
  rw [cyclicFourChar_comm p.2⁻¹ p.2]
  linear_combination (-cyclicFourChar p.1 p.1 * cyclicFourChar p.2 p.2⁻¹) * h1

/-- The function `v(a, b) = i^{a² - b²}` is a ribbon element for
`R = ∑ i^{ac+bd} δ_{(a,b)} ⊗ δ_{(c,d)}`: it is the product of the Drinfeld element
`u(a, b) = i^{-a²-b²}` and the character `(a, b) ↦ (-1)^a`. -/
theorem isRibbon_rFlip : IsRibbon rFlip vFlip := by
  have h := isRibbon_ofFun₂_mul (χ := flipChar) (χ' := fun p q => star (flipChar p q))
    (fun p q => by rw [mul_comm]; exact star_flipChar_mul p q) flipChar_mul_left flipChar_mul_right
    (g := fun p => cyclicFourChar p.1 p.1 ^ 2)
    (fun p q => by
      rw [Prod.fst_mul, cyclicFourChar_mul_left, cyclicFourChar_mul_right, cyclicFourChar_mul_right,
        cyclicFourChar_comm q.1 p.1]
      linear_combination cyclicFourChar p.1 p.1 ^ 2 * cyclicFourChar q.1 q.1 ^ 2 *
        cyclicFourChar_pow_four p.1 q.1)
    (fun p => by rw [← pow_add]; exact cyclicFourChar_pow_four p.1 p.1)
  rw [← vFlip_eq] at h
  exact h

theorem vFlip_apply (p : FlipGroup) :
    vFlip p = cyclicFourChar p.1 p.1 * cyclicFourChar p.2⁻¹ p.2 := rfl

/-- **Non-example with `v* = v` and `v² ≠ 1`: a self-adjoint ribbon element that is not unitary.**
The functions on `ℤ/4 × ℤ/4` with `f*(a, b) = conj f(b, a)` and
`R = ∑ i^{ac+bd} δ_{(a,b)} ⊗ δ_{(c,d)}` form a quasitriangular Hopf `*`-algebra, and
`v(a, b) = i^{a² - b²}` is a ribbon element with `v² = u S(u)`, `ε(v) = 1` and `v* = v`. But `v` is
not a ribbon `*`-element: `v* v = v²` takes the value `-1` at `(1, 0)`. So the clause `v* = v⁻¹`
is not the clause `v* = v`, also on the elements that the latter admits. -/
theorem not_isRibbonStar_rFlip :
    IsQuasitriangularStar rFlip ∧ IsRibbon rFlip vFlip ∧
      vFlip * vFlip = drinfeldElement rFlip * antipode ℂ (drinfeldElement rFlip) ∧
      counit (R := ℂ) vFlip = 1 ∧ star vFlip = vFlip ∧ vFlip * vFlip ≠ 1 ∧
      ¬ IsRibbonStar rFlip vFlip := by
  have hinv : ∀ p q, flipChar p q * star (flipChar p q) = 1 := fun p q => by
    rw [mul_comm]
    exact star_flipChar_mul p q
  have hu : drinfeldElement rFlip = fun p => flipChar p p⁻¹ := drinfeldElement_ofFun₂ flipChar
  have hrib : IsRibbon rFlip (drinfeldElement rFlip) := by
    rw [hu]
    exact isRibbon_ofFun₂ hinv flipChar_mul_left flipChar_mul_right
  have hS : antipode ℂ (drinfeldElement rFlip) = drinfeldElement rFlip := hrib.antipode_eq
  have hstar : star vFlip = vFlip := by
    funext p
    have e1 := star_cyclicFourChar_mul p.2 p.2
    have e2 := mul_inv_left_eq_one (χ' := fun x y => star (cyclicFourChar x y))
      (fun x y => by rw [mul_comm]; exact star_cyclicFourChar_mul x y) cyclicFourChar_mul_left
      p.2 p.2
    have e3 := star_cyclicFourChar_mul p.1⁻¹ p.1
    have e4 := mul_inv_left_eq_one (χ' := fun x y => star (cyclicFourChar x y))
      (fun x y => by rw [mul_comm]; exact star_cyclicFourChar_mul x y) cyclicFourChar_mul_left
      p.1 p.1
    rw [star_flipFun_apply, vFlip_apply, vFlip_apply, Prod.fst_swap, Prod.snd_swap, star_mul']
    linear_combination (-(star (cyclicFourChar p.2 p.2) * star (cyclicFourChar p.1⁻¹ p.1) *
      cyclicFourChar p.1⁻¹ p.1 * cyclicFourChar p.1 p.1)) * e2 -
      star (cyclicFourChar p.2 p.2) * star (cyclicFourChar p.1⁻¹ p.1) * e4 +
      cyclicFourChar p.2⁻¹ p.2 * cyclicFourChar p.1 p.1 * star (cyclicFourChar p.1⁻¹ p.1) *
        cyclicFourChar p.1⁻¹ p.1 * e1 + cyclicFourChar p.2⁻¹ p.2 * cyclicFourChar p.1 p.1 * e3
  have hne : vFlip * vFlip ≠ 1 := fun h => by
    have h1 := congrFun h (Multiplicative.ofAdd 1, 1)
    change vFlip (Multiplicative.ofAdd 1, 1) * vFlip (Multiplicative.ofAdd 1, 1) = 1 at h1
    rw [vFlip_apply, cyclicFourChar_ofAdd_one, inv_one, cyclicFourChar_one_one, mul_one,
      Complex.I_mul_I] at h1
    norm_num at h1
  refine ⟨isQuasitriangularStar_rFlip, isRibbon_rFlip, ?_, ?_, hstar, hne, fun h => hne ?_⟩
  · rw [hS, hu, vFlip_eq]
    funext p
    change flipChar p p⁻¹ * cyclicFourChar p.1 p.1 ^ 2 *
      (flipChar p p⁻¹ * cyclicFourChar p.1 p.1 ^ 2) = flipChar p p⁻¹ * flipChar p p⁻¹
    linear_combination flipChar p p⁻¹ * flipChar p p⁻¹ * cyclicFourChar_pow_four p.1 p.1
  · change vFlip 1 = 1
    rw [vFlip_apply]
    simp [cyclicFourChar]
  · have h1 := h.star_mul_self
    rwa [hstar] at h1

end BicharacterModel

section Representations

variable {k H V W : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- `(τ ✷× τ')(ξ)(v ⊗ w) = τ(a) v ⊗ τ'(b) w` when `Δ(ξ) = a ⊗ b`.
Catalogue: qt-def-tensor-product-representation. -/
theorem tensorRep_apply_tmul (τ : H →ₐ[k] Module.End k V) (τ' : H →ₐ[k] Module.End k W)
    {x a b : H} (h : comul (R := k) x = a ⊗ₜ b) (v : V) (w : W) :
    Bialgebra.tensorRep τ τ' x (v ⊗ₜ w) = τ a v ⊗ₜ τ' b w := by
  have h' : Bialgebra.comulAlgHom k H x = a ⊗ₜ b := h
  simp [Bialgebra.tensorRep, h', Module.endTensorEndAlgHom_apply]

/-- The counit is a unit for `✷×`: `(ε ✷× τ)(ξ)(1 ⊗ w) = 1 ⊗ τ(ξ) w`.
Catalogue: qt-def-trivial-representation. -/
theorem tensorRep_unitRep_apply (τ : H →ₐ[k] Module.End k V) (x : H) (w : V) :
    Bialgebra.tensorRep (Bialgebra.unitRep k H) τ x ((1 : k) ⊗ₜ w) = (1 : k) ⊗ₜ τ x w := by
  have hx : Bialgebra.comulAlgHom k H x =
      ∑ i ∈ (ℛ k x).index, (ℛ k x).left i ⊗ₜ[k] (ℛ k x).right i := (ℛ k x).eq.symm
  conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ k x)]
  simp [Bialgebra.tensorRep, Bialgebra.unitRep, hx, Module.endTensorEndAlgHom_apply,
    TensorProduct.tmul_sum, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Module.algebraMap_end_apply]

/-- The contragredient `τ̄` lies in the conjugate class of `τ`, through the identity of `V*`.
Catalogue: qt-def-conjugate-dual-representation. -/
theorem isConjugateRep_dualRep (τ : H →ₐ[k] Module.End k V) : IsConjugateRep τ (dualRep τ) :=
  ⟨LinearEquiv.refl k _, fun _ => rfl⟩

end Representations

section Complex

private lemma algHom_complex_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (τ : ℂ →ₐ[ℂ] Module.End ℂ M) (x : ℂ) : τ x = algebraMap ℂ _ x := by
  simpa using τ.commutes x

private lemma comp_algebraMap_complex {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (C : M →ₗ[ℂ] N) (x : ℂ) :
    C ∘ₗ algebraMap ℂ (Module.End ℂ M) x = algebraMap ℂ (Module.End ℂ N) x ∘ₗ C := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul,
    LinearMap.smul_comp, Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.comp_id,
    LinearMap.id_comp]

/-- `λ : ℂ ⊗ ℂ → ℂ` is a Clebsch–Gordan map `ε ✷× ε → ε` for `H = ℂ`.
Catalogue: qt-def-clebsch-gordan-coefficients-2. -/
theorem lid_mem_clebschGordanSpace_complex :
    (TensorProduct.lid ℂ ℂ).toLinearMap ∈
      clebschGordanSpace (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ)
        (Bialgebra.unitRep ℂ ℂ) := by
  change ∀ x : ℂ, _
  intro x
  rw [algHom_complex_apply, algHom_complex_apply, comp_algebraMap_complex]

/-- The fusion rule of three trivial (one-dimensional) representations of `ℂ` is `1`.
Catalogue: qt-def-clebsch-gordan-coefficients-2. -/
theorem fusionRule_unitRep_complex :
    fusionRule (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ) = 1 := by
  have htop : clebschGordanSpace (Bialgebra.unitRep ℂ ℂ) (Bialgebra.unitRep ℂ ℂ)
      (Bialgebra.unitRep ℂ ℂ) = ⊤ := by
    refine eq_top_iff.2 fun C _ => ?_
    change ∀ x : ℂ, _
    intro x
    rw [algHom_complex_apply, algHom_complex_apply, comp_algebraMap_complex]
  rw [fusionRule, htop, finrank_top, Module.finrank_linearMap, Module.finrank_tensorProduct,
    Module.finrank_self]

end Complex

section Unitary

/-- The trivial representation of a quasitriangular Hopf `*`-algebra is unitary.
Catalogue: qt-def-unitary-representation. -/
theorem isUnitaryRep_unitRep {𝕜 H : Type*} [RCLike 𝕜] [Ring H] [HopfAlgebra 𝕜 H] [StarRing H]
    [StarModule 𝕜 H] {R : H ⊗[𝕜] H} (hR : IsQuasitriangularStar R) :
    IsUnitaryRep (Bialgebra.unitRep 𝕜 H) := by
  have hc : ∀ y, Bialgebra.counitAlgHom 𝕜 H y = counit (R := 𝕜) y := fun _ => rfl
  intro x
  rw [Bialgebra.unitRep, AlgHom.comp_apply, AlgHom.comp_apply, hc, hc, hR.counit_star,
    Algebra.ofId_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, map_smulₛₗ, Module.End.one_eq_id, LinearMap.adjoint_id,
    starRingEnd_apply]

end Unitary

section UnitaryLaurent

open MonoidAlgebra

attribute [local instance] groupAlgebraStarRing groupAlgebraStarModule

/-- The character `χ_q : ℂ[ℤ] → ℂ`, `T ↦ q`, as a one-dimensional representation on `ℂ`. -/
noncomputable def charC (q : ℂ) (hq : q ≠ 0) : LaurentAlgebra →ₐ[ℂ] Module.End ℂ ℂ :=
  MonoidAlgebra.lift ℂ (Module.End ℂ ℂ) (Multiplicative ℤ)
    { toFun := fun n => algebraMap ℂ (Module.End ℂ ℂ) (q ^ n.toAdd)
      map_one' := by simp
      map_mul' := fun a b => by simp [toAdd_mul, zpow_add₀ hq] }

/-- `χ_q(c Tⁿ) = c qⁿ`. -/
theorem charC_single (q : ℂ) (hq : q ≠ 0) (g : Multiplicative ℤ) (c : ℂ) :
    charC q hq (single g c) = c • algebraMap ℂ _ (q ^ g.toAdd) := by
  simp [charC, MonoidAlgebra.lift_single]

/-- With `(∑ cₙ Tⁿ)* = ∑ conj(cₙ) T⁻ⁿ` on `ℂ[ℤ]`, the character `T ↦ q` with `|q| = 1` is a unitary
representation on `ℂ`.
Catalogue: qt-def-unitary-representation. -/
theorem isUnitaryRep_charC {q : ℂ} (hq : ‖q‖ = 1) :
    IsUnitaryRep (charC q (norm_ne_zero_iff.1 (hq ▸ one_ne_zero))) := by
  have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (hq ▸ one_ne_zero)
  have hconj : (starRingEnd ℂ) q = q⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hq, one_pow, inv_one, Complex.ofReal_one,
      mul_one]
  have hadj : ∀ c : ℂ, LinearMap.adjoint (algebraMap ℂ (Module.End ℂ ℂ) c) =
      algebraMap ℂ (Module.End ℂ ℂ) (starRingEnd ℂ c) := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smulₛₗ,
      Module.End.one_eq_id, LinearMap.adjoint_id]
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [star_zero, map_zero]
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, map_add]
  | single g c =>
    rw [groupAlgebra_star_single, charC_single, charC_single, map_smulₛₗ, hadj, toAdd_inv,
      zpow_neg, map_zpow₀, hconj, inv_zpow, starRingEnd_apply]

/-- The character `T ↦ 2` of `ℂ[ℤ]` is not unitary: `χ(T*) = χ(T⁻¹) = 1/2` but `χ(T)* = 2`.
Catalogue: qt-def-unitary-representation. -/
theorem not_isUnitaryRep_charC_two : ¬ IsUnitaryRep (charC 2 two_ne_zero) := by
  intro h
  have h1 := LinearMap.congr_fun (h laurentT) 1
  rw [groupAlgebra_star_single, charC_single, charC_single, map_smulₛₗ,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smulₛₗ,
    Module.End.one_eq_id, LinearMap.adjoint_id] at h1
  norm_num [map_ofNat] at h1

end UnitaryLaurent

section GroupAlgebra

/-- The character `χ_q : ℚ[ℤ] → ℚ`, `n ↦ qⁿ`, as a one-dimensional representation. -/
noncomputable def charZ (q : ℚ) (hq : q ≠ 0) :
    MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ] Module.End ℚ ℚ :=
  MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) (Multiplicative ℤ)
    { toFun := fun n => algebraMap ℚ (Module.End ℚ ℚ) (q ^ n.toAdd)
      map_one' := by simp
      map_mul' := fun a b => by simp [toAdd_mul, zpow_add₀ hq] }

private lemma charZ_single (q : ℚ) (hq : q ≠ 0) (g : Multiplicative ℤ) :
    charZ q hq (MonoidAlgebra.single g 1) = algebraMap ℚ _ (q ^ g.toAdd) := by
  simp [charZ, MonoidAlgebra.lift_single]

/-- The contragredient of `χ_q` is `χ_{q⁻¹}`: the generator acts on `ℚ*` by `q⁻¹`.
Catalogue: qt-def-conjugate-dual-representation. -/
theorem dualRep_charZ_single (q : ℚ) (hq : q ≠ 0) :
    dualRep (charZ q hq) (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) =
      algebraMap ℚ _ q⁻¹ := by
  have hS : antipode ℚ (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1 := by
    rw [MonoidAlgebra.antipode_single]; simp
  apply LinearMap.ext; intro f; apply LinearMap.ext_ring
  change Module.Dual.transpose (R := ℚ) (charZ q hq (antipode ℚ
    (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1))) f 1 = _
  rw [hS, charZ_single, Module.Dual.transpose_apply]
  simp only [toAdd_ofAdd, zpow_neg, zpow_one, LinearMap.comp_apply, Module.algebraMap_end_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_one]
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- `χ_2` is not in its own conjugate class: `χ_2 ≇ χ̃_2 = χ_{1/2}`.
Catalogue: qt-def-conjugate-dual-representation. -/
theorem not_isConjugateRep_chi_two :
    ¬ IsConjugateRep (charZ 2 two_ne_zero) (charZ 2 two_ne_zero) := by
  rintro ⟨e, he⟩
  have h1 := LinearMap.congr_fun (he (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)) 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, dualRep_charZ_single, charZ_single] at h1
  simp only [LinearEquiv.coe_coe, Module.algebraMap_end_apply, toAdd_ofAdd, zpow_one,
    map_smul] at h1
  have h2 : ((2 : ℚ) - 2⁻¹) • e 1 = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · exact one_ne_zero (e.injective (h3.trans e.map_zero.symm))

/-- `χ_{q⁻¹}` is in the conjugate class of `χ_q`, through `ℚ ≅ ℚ*`, `a ↦ (r ↦ r a)`.
Catalogue: qt-def-conjugate-dual-representation. -/
theorem isConjugateRep_charZ_inv (q : ℚ) (hq : q ≠ 0) :
    IsConjugateRep (charZ q hq) (charZ q⁻¹ (inv_ne_zero hq)) := by
  let e : ℚ ≃ₗ[ℚ] Module.Dual ℚ ℚ := (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).symm
  have h : (e.conjAlgEquiv ℚ).toAlgHom.comp (charZ q⁻¹ (inv_ne_zero hq)) =
      dualRep (charZ q hq) := by
    refine MonoidAlgebra.algHom_ext' (MonoidHom.ext_mint ?_) (Subsingleton.elim _ _)
    change e.conjAlgEquiv ℚ (charZ q⁻¹ (inv_ne_zero hq)
      (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)) =
        dualRep (charZ q hq) (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)
    rw [dualRep_charZ_single, ← AlgEquiv.commutes (e.conjAlgEquiv ℚ), charZ_single, toAdd_ofAdd,
      zpow_one]
  refine ⟨e, fun x => ?_⟩
  rw [← h]
  ext
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, AlgHom.coe_comp,
    AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply, LinearEquiv.symm_apply_apply]

/-- No nonzero Clebsch–Gordan map `χ_2 ✷× χ_3 → χ_5`: the fusion rule is `0` (`χ_2 ✷× χ_3 = χ_6`).
Catalogue: qt-def-clebsch-gordan-coefficients-2. -/
theorem fusionRule_chi_two_three_five :
    fusionRule (charZ 2 two_ne_zero) (charZ 3 three_ne_zero) (charZ 5 (by norm_num)) = 0 := by
  have hbot : clebschGordanSpace (charZ 2 two_ne_zero) (charZ 3 three_ne_zero)
      (charZ 5 (by norm_num)) = ⊥ := by
    refine eq_bot_iff.2 fun C hC => ?_
    have hC' : ∀ x, C ∘ₗ Bialgebra.tensorRep (charZ 2 two_ne_zero) (charZ 3 three_ne_zero) x =
        charZ 5 (by norm_num) x ∘ₗ C := hC
    have h := hC' (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)
    have hcomul : comul (R := ℚ) (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ)) =
        MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 ⊗ₜ
          MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 := by
      simp
    have h6 : ∀ a b : ℚ, C (a ⊗ₜ b) = 0 := fun a b => by
      have h1 := LinearMap.congr_fun h (a ⊗ₜ b)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_apply_tmul _ _ hcomul, charZ_single,
        charZ_single, charZ_single] at h1
      simp only [toAdd_ofAdd, zpow_one, Module.algebraMap_end_apply, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_smul, smul_smul] at h1
      have h3 : ((6 : ℚ) - 5) • C (a ⊗ₜ b) = 0 := by
        rw [sub_smul, sub_eq_zero]; convert h1 using 2; norm_num
      norm_num at h3
      exact h3
    exact (Submodule.mem_bot ℚ).2
      (TensorProduct.ext' fun a b => (h6 a b).trans (LinearMap.zero_apply _).symm)
  rw [fusionRule, hbot, finrank_bot]

/-- `χ_q` evaluates the central generator to its eigenvalue `q`.
Catalogue: qt-con-ribbon-eigenvalues-v-i-and-their-square-roots-i. -/
theorem isRibbonEigenvalue_charZ_single (q : ℚ) (hq : q ≠ 0) :
    IsRibbonEigenvalue (charZ q hq) (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) q := by
  simp [IsRibbonEigenvalue, charZ_single]

end GroupAlgebra

section Scalars

/-- A ribbon `*`-element acts on the trivial representation by `ε(v) = 1`.
Catalogue: qt-con-ribbon-eigenvalues-v-i-and-their-square-roots-i. -/
theorem HopfAlgebra.IsRibbonStar.isRibbonEigenvalue_unitRep {k H : Type*} [CommRing k] [Ring H]
    [HopfAlgebra k H] [StarRing k] [StarRing H] [StarModule k H] {R : H ⊗[k] H} {v : H}
    (h : IsRibbonStar R v) : IsRibbonEigenvalue (Bialgebra.unitRep k H) v 1 := by
  have hc : Bialgebra.counitAlgHom k H v = 1 := h.counit_eq
  simp [IsRibbonEigenvalue, Bialgebra.unitRep, hc]

/-- `-1` is a square root `κ` of the ribbon eigenvalue `1` of `v = 1` on the trivial representation.
Catalogue: qt-con-ribbon-eigenvalues-v-i-and-their-square-roots-i. -/
theorem isRibbonSquareRoot_unitRep_neg_one :
    IsRibbonSquareRoot (Bialgebra.unitRep ℚ ℚ) 1 (-1) := by
  simp [IsRibbonSquareRoot, IsRibbonEigenvalue]

/-- `2` is not a square root of the ribbon eigenvalue `1`.
Catalogue: qt-con-ribbon-eigenvalues-v-i-and-their-square-roots-i. -/
theorem not_isRibbonSquareRoot_unitRep_two :
    ¬ IsRibbonSquareRoot (Bialgebra.unitRep ℚ ℚ) 1 2 := by
  intro h
  have h1 := LinearMap.congr_fun (show _ = _ from h) 1
  norm_num [Module.algebraMap_end_apply] at h1

/-- `κ∗ = -1` combines `κ = -1` on the trivial representation of `ℚ`.
Catalogue: qt-def-central-element-combining-the-ribbon-square-roots. -/
theorem isCentralRibbonSquareRoot_neg_one :
    IsCentralRibbonSquareRoot (fun _ : Unit => Bialgebra.unitRep ℚ ℚ) (fun _ => -1) (-1) :=
  ⟨fun x => Commute.all _ _, fun _ => by simp⟩

/-- `1` does not combine `κ = -1`: it acts on the trivial representation by `1 ≠ -1`.
Catalogue: qt-def-central-element-combining-the-ribbon-square-roots. -/
theorem not_isCentralRibbonSquareRoot_one :
    ¬ IsCentralRibbonSquareRoot (fun _ : Unit => Bialgebra.unitRep ℚ ℚ) (fun _ => -1) 1 := by
  rintro ⟨-, h⟩
  have h1 := LinearMap.congr_fun (h ()) 1
  norm_num at h1

/-- `d = Tr τ(S(β u) v⁻¹ α) = 3 · 5 · 2⁻¹ · 2 = 15` for `S = id`, `α = 2`, `β = 3`, `u = 5`, `v = 2`
on the trivial representation of `ℚ`.
Catalogue: qt-def-quantum-dimension. -/
theorem quasiQuantumDimension_rat :
    quasiQuantumDimension (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 2 3 5 (Units.mk0 2 two_ne_zero)
      (Bialgebra.unitRep ℚ ℚ) = 15 := by
  have h1 : ∀ c : ℚ, Bialgebra.unitRep ℚ ℚ c = algebraMap ℚ _ c := fun c => by
    simpa using (Bialgebra.unitRep ℚ ℚ).commutes c
  norm_num [quasiQuantumDimension, h1, Algebra.algebraMap_eq_smul_one, LinearMap.trace_one]

/-- Hopf case (`α = β = 1`), `R = 1 ⊗ 1`, `v = 1`: the trivial representation has `d = 1`.
Catalogue: qt-def-quantum-dimension. -/
theorem quasiQuantumDimension_unitRep_hopf {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] :
    quasiQuantumDimension (antipode k) 1 1 (drinfeldElement (1 : H ⊗[k] H)) 1
      (Bialgebra.unitRep k H) = 1 := by
  simp [quasiQuantumDimension, drinfeldElement, Algebra.TensorProduct.one_def, LinearMap.trace_one]

end Scalars

section QuasiMatrix

/-- The antipode-type datum `S = ᵀ : M₂(ℚ) →ₐ M₂(ℚ)ᵐᵒᵖ` (the shape of `IsAntipode` in
`Canon.RingTheory.HopfAlgebra.QuasiHopf`), seen as a linear map `M₂(ℚ) → M₂(ℚ)`. -/
noncomputable def matrixTransposeOp :
    Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ :=
  (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ).toAlgHom

/-- On the matrix algebra `M₂(ℚ)`, which carries no `HopfAlgebra` instance, with
`S = ᵀ` (through `Hᵐᵒᵖ`), `α = diag(1, 2)`, `β = [[0, 1], [1, 0]]`, `u = [[1, 1], [0, 1]]`, `v = 1`
and the defining representation on `ℚ²`: `d = Tr((β u)ᵀ α) = 2`.
Catalogue: qt-def-quantum-dimension. -/
theorem quasiQuantumDimension_matrix :
    quasiQuantumDimension
      ((MulOpposite.opLinearEquiv ℚ).symm.toLinearMap ∘ₗ matrixTransposeOp.toLinearMap)
      !![1, 0; 0, 2] !![0, 1; 1, 0] !![1, 1; 0, 1] 1
      (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom = 2 := by
  unfold quasiQuantumDimension
  change LinearMap.trace ℚ _ (Matrix.toLin' _) = _
  rw [Matrix.trace_toLin'_eq]
  simp [matrixTransposeOp, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

end QuasiMatrix

section DualAgreement

variable {k H V : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]

/-- `dualRep τ` agrees with the left dual `HopfAlgebra.leftDualRep` of
`Canon.Algebra.Lie.UniversalEnveloping.Symmetrization` (AGS eq. 3.9) when `V` is made an
`H`-module through `τ`: both are `(ξ · f)(x) = f(τ(S ξ) x)`.
Catalogue: qt-def-conjugate-dual-representation. -/
theorem leftDualRep_compHom_eq_dualRep (τ : H →ₐ[k] Module.End k V) :
    letI : Module H V := Module.compHom V τ.toRingHom
    haveI : IsScalarTower k H V := ⟨fun c x v => by
      change τ (c • x) v = c • τ x v
      rw [map_smul, LinearMap.smul_apply]⟩
    leftDualRep k V = dualRep τ :=
  rfl

end DualAgreement

section RepAgreement

variable {k H V W : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- **Agreement.** `Bialgebra.tensorRep` is the source's `τ ✷× τ' = (τ ⊗ τ') ∘ Δ`: for any
expression `Δ(ξ) = ∑ᵢ ξ₁ᵢ ⊗ ξ₂ᵢ`, `(τ ✷× τ')(ξ) = ∑ᵢ τ(ξ₁ᵢ) ⊗ τ'(ξ₂ᵢ)` on `V ⊗ W`.
Catalogue: qt-def-tensor-product-representation. -/
theorem tensorRep_eq_sum_map (τ : H →ₐ[k] Module.End k V) (τ' : H →ₐ[k] Module.End k W)
    (x : H) {ι : Type*} (𝓡 : Coalgebra.Repr k x ι) :
    Bialgebra.tensorRep τ τ' x =
      ∑ i ∈ 𝓡.index, TensorProduct.map (τ (𝓡.left i)) (τ' (𝓡.right i)) := by
  have hx : Bialgebra.comulAlgHom k H x = ∑ i ∈ 𝓡.index, 𝓡.left i ⊗ₜ[k] 𝓡.right i := 𝓡.eq.symm
  simp [Bialgebra.tensorRep, hx, map_sum, Module.endTensorEndAlgHom_apply]
  rfl

/-- **Agreement.** `Bialgebra.unitRep` is the source's trivial representation: the counit acting on
the one-dimensional `k` by scalars, `ε(ξ) · id`, and a unit for `✷×` on both sides,
`(ε ✷× τ)(ξ) = τ(ξ) = (τ ✷× ε)(ξ)` through the unitors `k ⊗ V ≅ V ≅ V ⊗ k`.
Catalogue: qt-def-trivial-representation. -/
theorem unitRep_agreement (τ : H →ₐ[k] Module.End k V) (x : H) :
    Bialgebra.unitRep k H x = counit (R := k) x • LinearMap.id ∧
      (TensorProduct.lid k V).toLinearMap ∘ₗ Bialgebra.tensorRep (Bialgebra.unitRep k H) τ x =
        τ x ∘ₗ (TensorProduct.lid k V).toLinearMap ∧
      (TensorProduct.rid k V).toLinearMap ∘ₗ Bialgebra.tensorRep τ (Bialgebra.unitRep k H) x =
        τ x ∘ₗ (TensorProduct.rid k V).toLinearMap := by
  have hu : ∀ y : H, Bialgebra.unitRep k H y = counit (R := k) y • LinearMap.id := fun y => by
    rw [Bialgebra.unitRep, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    rfl
  have hl := Coalgebra.sum_counit_smul (ℛ k x)
  have hr : ∑ i ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).right i) • (ℛ k x).left i = x := by
    have h := congrArg (TensorProduct.rid k H) (Coalgebra.sum_tmul_counit_eq (ℛ k x))
    simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h
    exact h
  refine ⟨hu x, ?_, ?_⟩
  · refine TensorProduct.ext' fun c w => ?_
    conv_rhs => rw [← hl]
    simp [tensorRep_eq_sum_map _ _ x (ℛ k x), hu, map_sum, smul_smul, mul_comm]
  · refine TensorProduct.ext' fun w c => ?_
    conv_rhs => rw [← hr]
    simp [tensorRep_eq_sum_map _ _ x (ℛ k x), hu, map_sum, smul_smul, mul_comm]

end RepAgreement

namespace KleinTwistModel

open TensorProduct Coalgebra HopfAlgebra MonoidAlgebra

/-- The Klein four group `ℤ/2 × ℤ/2`, written multiplicatively.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
abbrev Klein := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

/-- The group algebra `ℂ[ℤ/2 × ℤ/2]`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
abbrev KleinAlg := MonoidAlgebra ℂ Klein

/-- The first generator `(g, 1)` of the Klein four group.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
abbrev ga : Klein := (Multiplicative.ofAdd 1, 1)

/-- The second generator `(1, g)` of the Klein four group.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
abbrev gb : Klein := (1, Multiplicative.ofAdd 1)

/-- The basis element `a` of `ℂ[ℤ/2 × ℤ/2]`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable abbrev a : KleinAlg := single ga 1

/-- The basis element `b` of `ℂ[ℤ/2 × ℤ/2]`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable abbrev b : KleinAlg := single gb 1

/-- The `*` of `ℂ[ℤ/2 × ℤ/2]`: conjugate the coefficients and send `g` to `θ(g)⁻¹`, where `θ`
swaps the two factors.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def kleinStar : KleinAlg →+* KleinAlg :=
  (mapDomainRingHom ℂ ((MulEquiv.prodComm : Klein ≃* Klein).toMonoidHom.comp
    (invMonoidHom : Klein →* Klein))).comp (mapRingHom Klein (starRingEnd ℂ))

/-- The `*` on a basis element: `(c g)* = conj(c) θ(g)⁻¹`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem kleinStar_single (g : Klein) (c : ℂ) :
    kleinStar (single g c) = single (Prod.swap g)⁻¹ (star c) := by
  simp [kleinStar, mapDomain_single]

/-- The `*` of `ℂ[ℤ/2 × ℤ/2]` is involutive.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem kleinStar_kleinStar (x : KleinAlg) : kleinStar (kleinStar x) = x := by
  have h : kleinStar.comp kleinStar = RingHom.id _ :=
    ringHom_ext (fun r => by simp [kleinStar_single])
      (fun m => by simp [kleinStar_single])
  exact RingHom.congr_fun h x

/-- `ℂ[ℤ/2 × ℤ/2]` is a `*`-ring under `(∑ c_g g)* = ∑ conj(c_g) θ(g)⁻¹`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable local instance kleinStarRing : StarRing KleinAlg where
  star := kleinStar
  star_involutive := kleinStar_kleinStar
  star_mul x y := by
    change kleinStar (x * y) = kleinStar y * kleinStar x
    rw [map_mul, mul_comm]
  star_add := map_add _

/-- The `*` on a basis element, through the `StarRing` instance.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem star_single (g : Klein) (c : ℂ) : star (single g c) = single (Prod.swap g)⁻¹ (star c) :=
  kleinStar_single g c

/-- The `*` of `ℂ[ℤ/2 × ℤ/2]` is conjugate-linear.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
local instance kleinStarModule : StarModule ℂ KleinAlg where
  star_smul r x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, star_add, hx, hy, star_add, smul_add]
    | single g c => rw [smul_single', star_single, star_single, smul_single', star_mul']

/-- `a² = 1`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem a_mul_a : a * a = 1 := by
  rw [single_mul_single, show ga * ga = 1 by decide, mul_one, ← MonoidAlgebra.one_def]

/-- `b² = 1`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem b_mul_b : b * b = 1 := by
  rw [single_mul_single, show gb * gb = 1 by decide, mul_one, ← MonoidAlgebra.one_def]

/-- The `*` exchanges the generators: `a* = b`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem star_a : star a = b := by
  rw [star_single, star_one, show (Prod.swap ga)⁻¹ = gb by decide]

/-- The `*` exchanges the generators: `b* = a`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem star_b : star b = a := by
  rw [star_single, star_one, show (Prod.swap gb)⁻¹ = ga by decide]

/-- The idempotent `p₊ = (1 + a)/2`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def pPlus : KleinAlg := (2⁻¹ : ℂ) • (1 + a)

/-- The idempotent `p₋ = (1 - a)/2`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def pMinus : KleinAlg := (2⁻¹ : ℂ) • (1 - a)

/-- `p₊² = p₊`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem pPlus_mul_pPlus : pPlus * pPlus = pPlus := by
  simp only [pPlus, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, a_mul_a]
  module

/-- `p₊ p₋ = 0`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem pPlus_mul_pMinus : pPlus * pMinus = 0 := by
  simp only [pPlus, pMinus, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, a_mul_a]
  module

/-- `p₋ p₊ = 0`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem pMinus_mul_pPlus : pMinus * pPlus = 0 := by
  rw [mul_comm, pPlus_mul_pMinus]

/-- `p₋² = p₋`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem pMinus_mul_pMinus : pMinus * pMinus = pMinus := by
  simp only [pMinus, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, a_mul_a]
  module

/-- `p₊ + p₋ = 1`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem pPlus_add_pMinus : pPlus + pMinus = 1 := by
  simp only [pPlus, pMinus]
  module

/-- The R-matrix `R = p₊ ⊗ 1 + p₋ ⊗ b = (1 ⊗ 1 + a ⊗ 1 + 1 ⊗ b - a ⊗ b)/2` of the bicharacter
`β(x, y) = (-1)^{x₁ y₂}` of the Klein four group.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def rMat : KleinAlg ⊗[ℂ] KleinAlg := pPlus ⊗ₜ[ℂ] 1 + pMinus ⊗ₜ[ℂ] b

/-- `R² = 1`: the R-matrix is its own inverse.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem rMat_mul_self : rMat * rMat = 1 := by
  simp only [rMat, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, pPlus_mul_pPlus,
    pPlus_mul_pMinus, pMinus_mul_pPlus, pMinus_mul_pMinus, one_mul, mul_one, b_mul_b,
    TensorProduct.zero_tmul, add_zero, zero_add]
  rw [← TensorProduct.add_tmul, pPlus_add_pMinus, Algebra.TensorProduct.one_def]

/-- `R₂₁ R₂₁ = 1`: the flipped R-matrix is its own inverse too.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem comm_rMat_mul_self :
    TensorProduct.comm ℂ KleinAlg KleinAlg rMat * TensorProduct.comm ℂ KleinAlg KleinAlg rMat
      = 1 := by
  change Algebra.TensorProduct.comm ℂ KleinAlg KleinAlg rMat *
    Algebra.TensorProduct.comm ℂ KleinAlg KleinAlg rMat = 1
  rw [← map_mul, rMat_mul_self, map_one]

/-- `R* = R` for the source's flipped `*` on `A ⊗ A`; with `R² = 1` the R-matrix is unitary.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem tensorStar_rMat : tensorStar rMat = rMat := by
  show TensorProduct.comm ℂ KleinAlg KleinAlg (star rMat) = rMat
  simp only [rMat, pPlus, pMinus, star_add, TensorProduct.star_tmul, star_one, star_b, star_smul,
    star_sub, star_a, star_inv₀, star_ofNat, map_add, map_sub, map_smul, TensorProduct.comm_tmul,
    add_tmul, sub_tmul, ← smul_tmul']
  module

/-- The ribbon element `v = p₊ + b p₋ = (1 + a + b - ab)/2`, the Drinfeld element of `R`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def ribbonV : KleinAlg := pPlus + b * pMinus

/-- **Example.** The twist `F = R'⁻¹` with `ι = id` (the source's remark after (3.7)): a twist
equivalence from `(ℂ[ℤ/2 × ℤ/2], R₂₁, v)` to `(ℂ[ℤ/2 × ℤ/2], R, v)` with the unitary twist
`F = R⁻¹ = R`. The R-clause reads `F₂₁ R₂₁ = R F`, both sides `1`; the group algebra is
commutative and cocommutative, so `Δ^op = Δ` and `S² = id`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def twistEquiv :
    StarTwistEquiv (TensorProduct.comm ℂ KleinAlg KleinAlg rMat) ribbonV rMat ribbonV where
  toAlgEquiv := AlgEquiv.refl
  map_star _ := rfl
  twist := rMat
  tensorStar_twist_mul := by rw [tensorStar_rMat, rMat_mul_self]
  twist_mul_tensorStar := by rw [tensorStar_rMat, rMat_mul_self]
  counit_apply _ := rfl
  antipode_apply _ := rfl
  comul_apply x := by
    rw [AlgEquiv.refl_toAlgHom, Algebra.TensorProduct.map_id, AlgHom.id_apply, mul_comm]; rfl
  map_rMatrix := by
    rw [AlgEquiv.refl_toAlgHom, Algebra.TensorProduct.map_id, AlgHom.id_apply,
      comm_rMat_mul_self, rMat_mul_self]
  map_ribbon := rfl

/-- The coproduct of a basis element `c g` of the group algebra: `Δ(c g) = g ⊗ c g`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem comul_single' (g : Klein) (c : ℂ) :
    comul (R := ℂ) (single g c) = single g 1 ⊗ₜ[ℂ] single g c := by
  rw [comul_single, CommSemiring.comul_apply]; rfl

/-- The coproduct is multiplicative.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem comul_mul' (x y : KleinAlg) : comul (R := ℂ) (x * y) = comul x * comul y := by
  rw [← Bialgebra.comulAlgHom_apply, map_mul, Bialgebra.comulAlgHom_apply,
    Bialgebra.comulAlgHom_apply]

/-- The element `b p₊` of the idempotent basis `p₊, p₋, b p₊, b p₋` of `ℂ[ℤ/2 × ℤ/2]`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def bp : KleinAlg := b * pPlus

/-- The element `b p₋` of the idempotent basis `p₊, p₋, b p₊, b p₋` of `ℂ[ℤ/2 × ℤ/2]`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def bq : KleinAlg := b * pMinus

/-- The multiplication table of the basis `p₊, p₋, b p₊, b p₋`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem mul_table :
    pPlus * bp = bp ∧ pPlus * bq = 0 ∧ pMinus * bp = 0 ∧ pMinus * bq = bq ∧
    bp * pPlus = bp ∧ bp * pMinus = 0 ∧ bq * pPlus = 0 ∧ bq * pMinus = bq ∧
    bp * bp = pPlus ∧ bp * bq = 0 ∧ bq * bp = 0 ∧ bq * bq = pMinus := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [bp, bq, mul_left_comm pPlus b, mul_left_comm pMinus b, mul_assoc,
      pPlus_mul_pPlus, pPlus_mul_pMinus, pMinus_mul_pPlus, pMinus_mul_pMinus, mul_zero] <;>
    simp only [← mul_assoc, b_mul_b, one_mul]

/-- `b = b p₊ + b p₋`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem b_eq : b = bp + bq := by
  rw [bp, bq, ← mul_add, pPlus_add_pMinus, mul_one]

/-- `x ⊗ 1 = x ⊗ p₊ + x ⊗ p₋`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem tmul_one_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (x : M) :
    x ⊗ₜ[ℂ] (1 : KleinAlg) = x ⊗ₜ pPlus + x ⊗ₜ pMinus := by
  rw [← tmul_add, pPlus_add_pMinus]

/-- `1 ⊗ x = p₊ ⊗ x + p₋ ⊗ x`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem one_tmul_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (x : M) :
    (1 : KleinAlg) ⊗ₜ[ℂ] x = pPlus ⊗ₜ x + pMinus ⊗ₜ x := by
  rw [← add_tmul, pPlus_add_pMinus]

/-- The R-matrix in the idempotent basis: `R = p₊ ⊗ p₊ + p₊ ⊗ p₋ + p₋ ⊗ b p₊ + p₋ ⊗ b p₋`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem rMat_eq : rMat = pPlus ⊗ₜ pPlus + pPlus ⊗ₜ pMinus + pMinus ⊗ₜ bp + pMinus ⊗ₜ bq := by
  rw [rMat, tmul_one_eq, b_eq, tmul_add, ← add_assoc]

/-- The flipped R-matrix in the idempotent basis.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem comm_rMat_eq : TensorProduct.comm ℂ KleinAlg KleinAlg rMat =
    pPlus ⊗ₜ pPlus + pMinus ⊗ₜ pPlus + bp ⊗ₜ pMinus + bq ⊗ₜ pMinus := by
  rw [rMat_eq]
  simp only [map_add, TensorProduct.comm_tmul]

/-- The coproducts of the basis `p₊, p₋, b p₊, b p₋`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem comul_basis :
    comul (R := ℂ) pPlus = pPlus ⊗ₜ pPlus + pMinus ⊗ₜ pMinus ∧
    comul (R := ℂ) pMinus = pPlus ⊗ₜ pMinus + pMinus ⊗ₜ pPlus ∧
    comul (R := ℂ) bp = bp ⊗ₜ bp + bq ⊗ₜ bq ∧
    comul (R := ℂ) bq = bp ⊗ₜ bq + bq ⊗ₜ bp := by
  have hP : comul (R := ℂ) pPlus = pPlus ⊗ₜ pPlus + pMinus ⊗ₜ pMinus := by
    simp only [pPlus, pMinus, map_smul, map_add, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, comul_single', add_tmul, tmul_add, sub_tmul, tmul_sub,
      tmul_smul, ← smul_tmul']
    module
  have hQ : comul (R := ℂ) pMinus = pPlus ⊗ₜ pMinus + pMinus ⊗ₜ pPlus := by
    simp only [pPlus, pMinus, map_smul, map_sub, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, comul_single', add_tmul, tmul_add, sub_tmul, tmul_sub,
      tmul_smul, ← smul_tmul']
    module
  refine ⟨hP, hQ, ?_, ?_⟩
  · rw [bp, comul_mul', hP, comul_single', mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    rfl
  · rw [bq, comul_mul', hQ, comul_single', mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    rfl

/-- Every element of the Klein four group is its own inverse, so the antipode of
`ℂ[ℤ/2 × ℤ/2]` is the identity.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem antipode_klein (x : KleinAlg) : antipode ℂ x = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single g c =>
    rw [MonoidAlgebra.antipode_single, show g⁻¹ = g by revert g; decide]
    rfl

/-- `(R₂₁)₂₁ = R`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem comm_comm_rMat :
    TensorProduct.comm ℂ KleinAlg KleinAlg (TensorProduct.comm ℂ KleinAlg KleinAlg rMat) = rMat :=
  by rw [rMat]; simp only [map_add, TensorProduct.comm_tmul]

/-- `R` is an R-matrix: `(ℂ[ℤ/2 × ℤ/2], R)` is quasitriangular.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem isQuasitriangular_rMat : IsQuasitriangular rMat where
  isUnit := IsUnit.of_mul_eq_one rMat rMat_mul_self
  comul_op h := by rw [Coalgebra.comm_comul, mul_comm]
  comul_left := by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := mul_table
    obtain ⟨c1, c2, -, -⟩ := comul_basis
    simp only [rMat_eq, map_add, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, c1,
      c2, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, one_tmul_eq, tmul_one_eq, add_tmul,
      mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, pPlus_mul_pPlus, pPlus_mul_pMinus,
      pMinus_mul_pPlus, pMinus_mul_pMinus, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
    abel
  comul_right := by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, -, -, -, -⟩ := mul_table
    obtain ⟨c1, c2, c3, c4⟩ := comul_basis
    simp only [rMat_eq, map_add, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, c1,
      c2, c3, c4, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.assoc_symm_tmul, tmul_one_eq, add_tmul, tmul_add,
      mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, pPlus_mul_pPlus, pPlus_mul_pMinus,
      pMinus_mul_pPlus, pMinus_mul_pMinus, t1, t2, t3, t4, t5, t6, t7, t8,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
    abel

/-- `R₂₁` is an R-matrix too: `(ℂ[ℤ/2 × ℤ/2], R₂₁)` is quasitriangular.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem isQuasitriangular_comm_rMat :
    IsQuasitriangular (TensorProduct.comm ℂ KleinAlg KleinAlg rMat) where
  isUnit := IsUnit.of_mul_eq_one _ comm_rMat_mul_self
  comul_op h := by rw [Coalgebra.comm_comul, mul_comm]
  comul_left := by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, -, -, -, -⟩ := mul_table
    obtain ⟨c1, c2, c3, c4⟩ := comul_basis
    simp only [comm_rMat_eq, map_add, Algebra.TensorProduct.map_tmul,
      Bialgebra.comulAlgHom_apply, c1, c2, c3, c4, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      one_tmul_eq, tmul_one_eq, add_tmul, mul_add, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, pPlus_mul_pPlus, pPlus_mul_pMinus, pMinus_mul_pPlus,
      pMinus_mul_pMinus, t1, t2, t3, t4, t5, t6, t7, t8,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
    abel
  comul_right := by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := mul_table
    obtain ⟨c1, c2, -, -⟩ := comul_basis
    simp only [comm_rMat_eq, map_add, Algebra.TensorProduct.map_tmul,
      Bialgebra.comulAlgHom_apply, c1, c2, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.assoc_symm_tmul,
      tmul_one_eq, add_tmul, tmul_add, mul_add, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, pPlus_mul_pPlus, pPlus_mul_pMinus, pMinus_mul_pPlus,
      pMinus_mul_pMinus, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
    abel

/-- The source's flipped `*` on a pure tensor: `(x ⊗ y)* = y* ⊗ x*`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem tensorStar_tmul' (x y : KleinAlg) : tensorStar (x ⊗ₜ[ℂ] y) = star y ⊗ₜ[ℂ] star x := rfl

/-- The flipped `*` commutes with the flip of the legs.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem tensorStar_comm (x : KleinAlg ⊗[ℂ] KleinAlg) :
    tensorStar (TensorProduct.comm ℂ KleinAlg KleinAlg x) =
      TensorProduct.comm ℂ KleinAlg KleinAlg (tensorStar x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [tensorStar]
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, tensorStar, star_add] at hx hy ⊢; rw [hx, hy]

/-- If `R` is an R-matrix and `tensorStar R * R = 1`, then with the swap-twisted `*`,
`(ℂ[ℤ/2 × ℤ/2], R)` is a quasitriangular Hopf `*`-algebra.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem isQuasitriangularStar_of {R : KleinAlg ⊗[ℂ] KleinAlg} (hR : IsQuasitriangular R)
    (hstar : tensorStar R * R = 1) : IsQuasitriangularStar R where
  isQuasitriangular := hR
  counit_star x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | single g c => rw [star_single, counit_single, counit_single]; rfl
  comul_star x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [tensorStar]
    | add x y hx hy => simp only [star_add, map_add, hx, hy, tensorStar]
    | single g c =>
      rw [star_single, comul_single', comul_single', tensorStar_tmul', star_single, star_single,
        star_one]
      rw [show single (Prod.swap g)⁻¹ (star c) = star c • (single (Prod.swap g)⁻¹ 1 : KleinAlg)
        by rw [smul_single', mul_one]]
      rw [TensorProduct.smul_tmul]
  antipode_star x := by rw [antipode_klein, antipode_klein]
  tensorStar_mul_self := hstar

/-- `v = p₊ + b p₋`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem ribbonV_eq : ribbonV = pPlus + bq := rfl

/-- `v² = 1`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem ribbonV_mul_self : ribbonV * ribbonV = 1 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := mul_table
  rw [ribbonV_eq, add_mul, mul_add, mul_add, pPlus_mul_pPlus, t2, t7, t12, add_zero, zero_add,
    pPlus_add_pMinus]

/-- `v* = v` for the swap-twisted `*`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem star_ribbonV : star ribbonV = ribbonV := by
  simp only [ribbonV, pPlus, pMinus, star_add, star_mul, star_smul, star_sub, star_one, star_a,
    star_b, star_inv₀, star_ofNat, mul_smul_comm, mul_sub, mul_one]
  module

/-- The Drinfeld element `u = ∑ S(r²) r¹` of `R` is `v`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem drinfeldElement_rMat : drinfeldElement rMat = ribbonV := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := mul_table
  simp only [drinfeldElement, comm_rMat_eq, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.mul'_apply, antipode_klein, pPlus_mul_pPlus, pMinus_mul_pPlus, t6, t8, add_zero]
  rfl

/-- The Drinfeld element of `R₂₁` is `v` too.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem drinfeldElement_comm_rMat :
    drinfeldElement (TensorProduct.comm ℂ KleinAlg KleinAlg rMat) = ribbonV := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := mul_table
  rw [drinfeldElement, comm_comm_rMat]
  simp only [rMat_eq, map_add, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.mul'_apply, antipode_klein, pPlus_mul_pPlus, pPlus_mul_pMinus,
    t3, t4, add_zero]
  rfl

/-- The ribbon identity `Δ(v) R₂₁ R = v ⊗ v`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem comul_ribbonV_mul :
    comul (R := ℂ) ribbonV * (TensorProduct.comm ℂ KleinAlg KleinAlg rMat * rMat) =
      ribbonV ⊗ₜ ribbonV := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := mul_table
  obtain ⟨c1, c2, c3, c4⟩ := comul_basis
  simp only [ribbonV_eq, rMat_eq, map_add, TensorProduct.comm_tmul, c1, c4, tmul_add, add_tmul,
    mul_add,
    add_mul, Algebra.TensorProduct.tmul_mul_tmul, pPlus_mul_pPlus, pPlus_mul_pMinus,
    pMinus_mul_pPlus, pMinus_mul_pMinus, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add]
  abel

/-- `ε(v) = 1`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem counit_ribbonV : counit (R := ℂ) ribbonV = 1 := by
  simp [ribbonV, pPlus, pMinus, Bialgebra.counit_mul]
  norm_num

/-- `(ℂ[ℤ/2 × ℤ/2], R, v)` is a ribbon Hopf `*`-algebra, the target of the example.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem isRibbonStar_rMat : IsRibbonStar rMat ribbonV where
  isQuasitriangularStar := isQuasitriangularStar_of isQuasitriangular_rMat
    (by rw [tensorStar_rMat, rMat_mul_self])
  isRibbon :=
    { isQuasitriangular := isQuasitriangular_rMat
      isUnit := IsUnit.of_mul_eq_one _ ribbonV_mul_self
      commute := fun x => Commute.all _ x
      comul_mul := comul_ribbonV_mul
      antipode_eq := antipode_klein _
      mul_self := by rw [drinfeldElement_rMat, antipode_klein]
      counit_eq_one := counit_ribbonV }
  mul_self_eq := by rw [drinfeldElement_rMat, antipode_klein]
  counit_eq := counit_ribbonV
  star_mul_self := by rw [star_ribbonV, ribbonV_mul_self]

/-- `(ℂ[ℤ/2 × ℤ/2], R₂₁, v)` is a ribbon Hopf `*`-algebra, the source of the example.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem isRibbonStar_comm_rMat :
    IsRibbonStar (TensorProduct.comm ℂ KleinAlg KleinAlg rMat) ribbonV where
  isQuasitriangularStar := isQuasitriangularStar_of isQuasitriangular_comm_rMat
    (by rw [tensorStar_comm, tensorStar_rMat, comm_rMat_mul_self])
  isRibbon :=
    { isQuasitriangular := isQuasitriangular_comm_rMat
      isUnit := IsUnit.of_mul_eq_one _ ribbonV_mul_self
      commute := fun x => Commute.all _ x
      comul_mul := by rw [comm_comm_rMat, mul_comm rMat, comul_ribbonV_mul]
      antipode_eq := antipode_klein _
      mul_self := by rw [drinfeldElement_comm_rMat, antipode_klein]
      counit_eq_one := counit_ribbonV }
  mul_self_eq := by rw [drinfeldElement_comm_rMat, antipode_klein]
  counit_eq := counit_ribbonV
  star_mul_self := by rw [star_ribbonV, ribbonV_mul_self]

/-- The coefficient of a group element `g`, as a linear form on `ℂ[ℤ/2 × ℤ/2]`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def coeffAt (g : Klein) : KleinAlg →ₗ[ℂ] ℂ :=
  Finsupp.lapply g ∘ₗ (coeffLinearEquiv ℂ : KleinAlg ≃ₗ[ℂ] Klein →₀ ℂ).toLinearMap

/-- The coefficient of `g ⊗ h`, as a linear form on `ℂ[ℤ/2 × ℤ/2] ⊗ ℂ[ℤ/2 × ℤ/2]`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
noncomputable def coeffPair (g h : Klein) : KleinAlg ⊗[ℂ] KleinAlg →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (coeffAt g) (coeffAt h))

/-- The coefficient of `a ⊗ b` in `R` is `-1/2`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem coeffPair_rMat : coeffPair ga gb rMat = -2⁻¹ := by
  simp +decide [coeffPair, coeffAt, rMat, pPlus, pMinus, MonoidAlgebra.one_def]

/-- The coefficient of `a ⊗ b` in `R₂₁` is `0`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem coeffPair_comm_rMat :
    coeffPair ga gb (TensorProduct.comm ℂ KleinAlg KleinAlg rMat) = 0 := by
  simp +decide [coeffPair, coeffAt, rMat, pPlus, pMinus, MonoidAlgebra.one_def]

/-- The R-matrix is not symmetric: `R₂₁ ≠ R`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem comm_rMat_ne : TensorProduct.comm ℂ KleinAlg KleinAlg rMat ≠ rMat := by
  intro h
  have h1 := congrArg (coeffPair ga gb) h
  rw [coeffPair_comm_rMat, coeffPair_rMat] at h1
  norm_num at h1

/-- **Non-degenerate.** The twist of `twistEquiv` is not flip-symmetric: `F₂₁ ≠ F`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem twistEquiv_twist_comm_ne :
    TensorProduct.comm ℂ KleinAlg KleinAlg twistEquiv.twist ≠ twistEquiv.twist :=
  comm_rMat_ne

/-- **Non-degenerate.** The twist of `twistEquiv` is not `1 ⊗ 1`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem twistEquiv_twist_ne_one : twistEquiv.twist ≠ 1 := by
  intro h
  apply comm_rMat_ne
  change rMat = 1 at h
  rw [h, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul]

/-- **Non-degenerate.** The R-clause of the example is not idle: with `ι = id` and the trivial
twist `F = 1 ⊗ 1` it fails, `F₂₁ R₂₁ ≠ R F`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem rClause_fails_for_one :
    TensorProduct.comm ℂ KleinAlg KleinAlg (1 : KleinAlg ⊗[ℂ] KleinAlg) *
        TensorProduct.comm ℂ KleinAlg KleinAlg rMat ≠ rMat * 1 := by
  rw [Algebra.TensorProduct.one_def, TensorProduct.comm_tmul, ← Algebra.TensorProduct.one_def,
    one_mul, mul_one]
  exact comm_rMat_ne

/-- **Non-degenerate.** The R-clause of the example fails in the unflipped reading
`F (ι ⊗ ι)(R₂₁) = R F`: the flip `F₂₁` in the module's clause is exercised.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem rClause_fails_unflipped :
    twistEquiv.twist * TensorProduct.comm ℂ KleinAlg KleinAlg rMat ≠ rMat * twistEquiv.twist := by
  intro h
  change rMat * TensorProduct.comm ℂ KleinAlg KleinAlg rMat = rMat * rMat at h
  apply comm_rMat_ne
  have h1 := congrArg (rMat * ·) h
  simp only [← mul_assoc, rMat_mul_self, one_mul, mul_one] at h1
  exact h1

/-- **Non-degenerate.** The ribbon element of the example is not `1`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem ribbonV_ne_one : ribbonV ≠ 1 := by
  intro h
  have h1 := congrArg (coeffAt gb) h
  simp +decide [coeffAt, ribbonV, pPlus, pMinus, MonoidAlgebra.one_def, mul_sub,
    single_mul_single] at h1

/-- A quasitriangular Hopf `*`-algebra whose R-matrix is not `1 ⊗ 1`: the group algebra of the
Klein four group with `(c g)* = c̄ θ(g)⁻¹` (`θ` swaps the two factors) and the R-matrix
`R = p₊ ⊗ 1 + p₋ ⊗ b` of the bicharacter `(-1)^{x₁ y₂}`. Here `R ≠ 1 ⊗ 1` and `R₂₁ ≠ R`, so the
clause `(R*)₂₁ R = 1` is exercised on a non-symmetric element.
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangularStar_rMat :
    IsQuasitriangularStar rMat ∧ rMat ≠ 1 ∧
      TensorProduct.comm ℂ KleinAlg KleinAlg rMat ≠ rMat :=
  ⟨isRibbonStar_rMat.isQuasitriangularStar, twistEquiv_twist_ne_one, comm_rMat_ne⟩

/-- The same algebra is a ribbon Hopf `*`-algebra with ribbon element `v = p₊ + b p₋`, which is
the Drinfeld element of `R` and is not `1`.
Catalogue: qt-def-ribbon-element. -/
theorem isRibbonStar_rMat_ribbonV :
    IsRibbonStar rMat ribbonV ∧ drinfeldElement rMat = ribbonV ∧ ribbonV ≠ 1 :=
  ⟨isRibbonStar_rMat, drinfeldElement_rMat, ribbonV_ne_one⟩

/-- For this `R` the element `1` is not a ribbon `*`-element, although it is central, unitary,
fixed by the antipode and `1 · 1 = u S(u)`: the clause `Δ(v) R₂₁ R = v ⊗ v` fails, since
`R₂₁ R ≠ 1 ⊗ 1`.
Catalogue: qt-def-ribbon-element. -/
theorem not_isRibbonStar_rMat_one : ¬ IsRibbonStar rMat (1 : KleinAlg) := by
  intro h
  have h1 := h.isRibbon.comul_mul
  rw [Bialgebra.comul_one, one_mul, ← Algebra.TensorProduct.one_def] at h1
  apply comm_rMat_ne
  have h2 := congrArg (· * rMat) h1
  simpa only [mul_assoc, rMat_mul_self, mul_one, one_mul] using h2

/-- A twist equivalence with a twist that is not `1 ⊗ 1`: the identity of the Klein group algebra
with the twist `F = R` carries `(R₂₁, v)` to `(R, v)` (the remark after (3.7): `F = R'⁻¹`, here
`R⁻¹ = R`).
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem exists_starTwistEquiv_klein :
    ∃ e : StarTwistEquiv (TensorProduct.comm ℂ KleinAlg KleinAlg rMat) ribbonV rMat ribbonV,
      e.toAlgEquiv = AlgEquiv.refl ∧ e.twist = rMat :=
  ⟨twistEquiv, rfl, rfl⟩

/-- The flip in the R-clause `F₂₁ (ι ⊗ ι)(R) = R' F` is felt: over the identity of the Klein
group algebra no twist carrying `R₂₁` to `R` is symmetric; in particular none is `1 ⊗ 1` or of the
form `Δ(u)(u⁻¹ ⊗ u⁻¹)` (fails for the clause `F (ι ⊗ ι)(R) = R' F`, which every twist there would
contradict).
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem comm_twist_ne_of_klein
    (e : StarTwistEquiv (TensorProduct.comm ℂ KleinAlg KleinAlg rMat) ribbonV rMat ribbonV)
    (h : e.toAlgEquiv = AlgEquiv.refl) :
    TensorProduct.comm ℂ KleinAlg KleinAlg e.twist ≠ e.twist := by
  intro hs
  have h1 := e.map_rMatrix
  rw [hs, h, AlgEquiv.refl_toAlgHom, Algebra.TensorProduct.map_id, AlgHom.id_apply,
    mul_comm rMat] at h1
  apply comm_rMat_ne
  have h2 := congrArg (tensorStar e.twist * ·) h1
  simpa only [← mul_assoc, e.tensorStar_twist_mul, one_mul] using h2

/-- A second R-matrix of the Klein four group algebra,
`R' = p₊ ⊗ 1 + p₋ ⊗ a = (1 ⊗ 1 + a ⊗ 1 + 1 ⊗ a - a ⊗ a)/2`, of the bicharacter
`β(x, y) = (-1)^{x₁ y₁}`.
Catalogue: qt-def-hopf-algebra. -/
noncomputable def rA : KleinAlg ⊗[ℂ] KleinAlg := pPlus ⊗ₜ[ℂ] 1 + pMinus ⊗ₜ[ℂ] a

/-- `R'` is the R-matrix of the pair `(a, a)` of group-like involutions.
Catalogue: qt-def-hopf-algebra. -/
theorem rA_eq : rA = Hopf.Bicharacter.rMatrix ℂ a a := by
  simp only [rA, pPlus, pMinus, Hopf.Bicharacter.rMatrix, Hopf.Bicharacter.tensor, invOf_eq_inv,
    TensorProduct.smul_tmul', TensorProduct.add_tmul, TensorProduct.sub_tmul, smul_add, smul_sub]
  module

/-- `R'` is an R-matrix: `(ℂ[ℤ/2 × ℤ/2], R')` is quasitriangular.
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangular_rA : IsQuasitriangular rA := by
  rw [rA_eq]
  exact isQuasitriangular_iff_isUniversalRMatrix.2 (Hopf.Bicharacter.isUniversalRMatrix_rMatrix
    (MonoidAlgebra.isGroupLikeElem_of _) (MonoidAlgebra.isGroupLikeElem_of _) a_mul_a a_mul_a)

/-- `R'² = 1`: the second R-matrix is its own inverse.
Catalogue: qt-def-hopf-algebra. -/
theorem rA_mul_self : rA * rA = 1 := by
  rw [rA_eq, Hopf.Bicharacter.rMatrix_mul_self a a a_mul_a a_mul_a]

/-- The adjoint of `R'` for the flipped `*` is `1 ⊗ q₊ + b ⊗ q₋` with `q± = (1 ± b)/2`.
Catalogue: qt-def-hopf-algebra. -/
theorem tensorStar_rA : tensorStar rA =
    (1 : KleinAlg) ⊗ₜ[ℂ] ((2⁻¹ : ℂ) • (1 + b)) + b ⊗ₜ[ℂ] ((2⁻¹ : ℂ) • (1 - b)) := by
  show TensorProduct.comm ℂ KleinAlg KleinAlg (star rA) = _
  simp only [rA, pPlus, pMinus, star_add, TensorProduct.star_tmul, star_one, star_smul, star_sub,
    star_a, star_inv₀, star_ofNat, map_add, TensorProduct.comm_tmul]

/-- The coefficient of `a ⊗ a` in `R'` is `-1/2`.
Catalogue: qt-def-hopf-algebra. -/
theorem coeffPair_rA : coeffPair ga ga rA = -2⁻¹ := by
  simp +decide [coeffPair, coeffAt, rA, pPlus, pMinus, MonoidAlgebra.one_def]

/-- The coefficient of `a ⊗ a` in the adjoint of `R'` is `0`.
Catalogue: qt-def-hopf-algebra. -/
theorem coeffPair_tensorStar_rA : coeffPair ga ga (tensorStar rA) = 0 := by
  rw [tensorStar_rA]
  simp +decide [coeffPair, coeffAt, MonoidAlgebra.one_def]

/-- The second R-matrix is not unitary for the flipped `*`: `(R')* R' ≠ 1 ⊗ 1`, since `R'` is its
own inverse and `(R')* ≠ R'`.
Catalogue: qt-def-hopf-algebra. -/
theorem tensorStar_rA_mul_ne : tensorStar rA * rA ≠ 1 := by
  intro h
  have h1 : tensorStar rA = rA := by
    have h2 := congrArg (· * rA) h
    simpa only [mul_assoc, rA_mul_self, mul_one, one_mul] using h2
  have h3 := congrArg (coeffPair ga ga) h1
  rw [coeffPair_tensorStar_rA, coeffPair_rA] at h3
  norm_num at h3

/-- Something that fails the notion by its unitarity condition alone. With the same `*`, for which
`(ℂ[ℤ/2 × ℤ/2], R)` is a quasitriangular Hopf `*`-algebra, the R-matrix `R' = p₊ ⊗ 1 + p₋ ⊗ a`
makes the algebra quasitriangular, but `(ℂ[ℤ/2 × ℤ/2], R')` is not a quasitriangular Hopf
`*`-algebra: `(R')* = 1 ⊗ q₊ + b ⊗ q₋` is not the inverse of `R'`.
Catalogue: qt-def-hopf-algebra. -/
theorem not_isQuasitriangularStar_rA : IsQuasitriangular rA ∧ ¬ IsQuasitriangularStar rA :=
  ⟨isQuasitriangular_rA, fun h => tensorStar_rA_mul_ne h.tensorStar_mul_self⟩

end KleinTwistModel

/-! ### StarTwistEquiv on a non-commutative algebra

A coboundary twist on the group algebra of the non-abelian group `S₃ × ℤ/2`: the isomorphism is the
conjugation by a unitary that is neither central nor a group element, it is not a coalgebra map, and
the twist does not commute with the coproduct. This tests clause (3) of a twist equivalence,
`(ι ⊗ ι)(Δ ξ) = F⁻¹ Δ(ι ξ) F`, with its orientation. -/

section ConjugationTwist

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [StarRing k] [StarRing H]
  [StarModule k H]

/-- The flipped `*` of `H ⊗ H` reverses products. -/
theorem tensorStar_mul_rev (x y : H ⊗[k] H) : tensorStar (x * y) = tensorStar y * tensorStar x := by
  change TensorProduct.comm k H H (star (x * y)) = _
  rw [star_mul]
  exact map_mul (Algebra.TensorProduct.comm k H H) (star y) (star x)

omit [StarRing k] [StarRing H] [StarModule k H] in
/-- The flip of the two legs of `H ⊗ H` is multiplicative. -/
theorem tensorComm_mul (x y : H ⊗[k] H) : TensorProduct.comm k H H (x * y) =
    TensorProduct.comm k H H x * TensorProduct.comm k H H y :=
  map_mul (Algebra.TensorProduct.comm k H H) x y

omit [StarRing k] [StarModule k H] in
/-- Conjugating both legs by `w` is conjugation by `w ⊗ w`. -/
theorem map_conjStarAlgAut (w : unitary H) (y : H ⊗[k] H) :
    Algebra.TensorProduct.map (Unitary.conjStarAlgAut k H w).toAlgEquiv.toAlgHom
        (Unitary.conjStarAlgAut k H w).toAlgEquiv.toAlgHom y =
      (w : H) ⊗ₜ[k] (w : H) * y * (star (w : H) ⊗ₜ[k] star (w : H)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
    rfl
  | add a b ha hb => rw [map_add, ha, hb, mul_add, add_mul]

omit [StarModule k H] in
/-- Clause (3) of a twist equivalence in the source's form, `(ι ⊗ ι)(Δ ξ) = F⁻¹ Δ'(ι ξ) F` with
`F⁻¹ = F*` for the flipped `*`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem HopfAlgebra.StarTwistEquiv.map_comul {H' : Type*} [Ring H'] [HopfAlgebra k H']
    [StarRing H'] [StarModule k H'] {R : H ⊗[k] H} {v : H} {R' : H' ⊗[k] H'} {v' : H'}
    (e : StarTwistEquiv R v R' v') (x : H) :
    Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom (comul (R := k) x) =
      tensorStar e.twist * comul (R := k) (e.toAlgEquiv x) * e.twist := by
  rw [mul_assoc, ← e.comul_apply, ← mul_assoc, e.tensorStar_twist_mul, one_mul]

/-- **Coboundary twist.** In a quasitriangular Hopf `*`-algebra with a central `v`, conjugation
`ι(x) = w x w*` by a unitary `w` with `S(w) = w*` is a twist equivalence of `(H, R, v)` with itself,
with twist `F = Δ(w) (w* ⊗ w*)`: then `F* = (w ⊗ w) Δ(w*) = F⁻¹`, `F (ι ⊗ ι)(Δ x) = Δ(ι x) F` and
`F₂₁ (ι ⊗ ι)(R) = R F` because `Δᵒᵖ(w) R = R Δ(w)`. Neither `ι` nor `F` need be trivial. -/
noncomputable def starTwistEquivConj {R : H ⊗[k] H} {v : H} (hR : IsQuasitriangularStar R)
    (hv : ∀ x, Commute v x) (w : unitary H) (hS : antipode k (w : H) = star (w : H)) :
    StarTwistEquiv R v R v where
  toAlgEquiv := (Unitary.conjStarAlgAut k H w).toAlgEquiv
  map_star x := map_star (Unitary.conjStarAlgAut k H w) x
  twist := comul (R := k) (w : H) * (star (w : H) ⊗ₜ[k] star (w : H))
  tensorStar_twist_mul := by
    rw [tensorStar_mul_rev, tensorStar_tmul, star_star, ← hR.comul_star, mul_assoc,
      ← mul_assoc (comul (star (w : H))), ← Bialgebra.comul_mul,
      Unitary.star_mul_self_of_mem w.prop, Bialgebra.comul_one, one_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Unitary.mul_star_self_of_mem w.prop,
      Algebra.TensorProduct.one_def]
  twist_mul_tensorStar := by
    rw [tensorStar_mul_rev, tensorStar_tmul, star_star, ← hR.comul_star, mul_assoc,
      ← mul_assoc (star (w : H) ⊗ₜ[k] star (w : H)), Algebra.TensorProduct.tmul_mul_tmul,
      Unitary.star_mul_self_of_mem w.prop, ← Algebra.TensorProduct.one_def, one_mul,
      ← Bialgebra.comul_mul, Unitary.mul_star_self_of_mem w.prop, Bialgebra.comul_one]
  counit_apply x := by
    change counit (R := k) ((w : H) * x * star (w : H)) = _
    rw [Bialgebra.counit_mul, Bialgebra.counit_mul, mul_right_comm, ← Bialgebra.counit_mul,
      Unitary.mul_star_self_of_mem w.prop, Bialgebra.counit_one, one_mul]
  antipode_apply x := by
    change (w : H) * antipode k x * star (w : H) = antipode k ((w : H) * x * star (w : H))
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, hR.antipode_star, hS, star_star,
      mul_assoc]
  comul_apply x := by
    rw [map_conjStarAlgAut]
    change _ = comul (R := k) ((w : H) * x * star (w : H)) * _
    rw [Bialgebra.comul_mul, Bialgebra.comul_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (star (w : H) ⊗ₜ[k] star (w : H)), Algebra.TensorProduct.tmul_mul_tmul,
      Unitary.star_mul_self_of_mem w.prop, ← Algebra.TensorProduct.one_def, one_mul,
      ← mul_assoc (comul (star (w : H))), ← Bialgebra.comul_mul,
      Unitary.star_mul_self_of_mem w.prop, Bialgebra.comul_one, one_mul]
  map_rMatrix := by
    rw [map_conjStarAlgAut, tensorComm_mul, TensorProduct.comm_tmul]
    simp only [mul_assoc]
    rw [← mul_assoc (star (w : H) ⊗ₜ[k] star (w : H)), Algebra.TensorProduct.tmul_mul_tmul,
      Unitary.star_mul_self_of_mem w.prop, ← Algebra.TensorProduct.one_def, one_mul,
      ← mul_assoc, hR.isQuasitriangular.comul_op, mul_assoc]
  map_ribbon := by
    change (w : H) * v * star (w : H) = v
    rw [← (hv (w : H)).eq, mul_assoc, Unitary.mul_star_self_of_mem w.prop, mul_one]

/-- **Coboundary twists.** In a quasitriangular Hopf `*`-algebra `(H, R)` with a central `v`, for
every unitary `w` with `S(w) = w*` there is a twist equivalence of `(H, R, v)` with itself whose
isomorphism is `x ↦ w x w*` and whose twist is `Δ(w) (w* ⊗ w*)`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem exists_starTwistEquiv_of_unitary {R : H ⊗[k] H} {v : H} (hR : IsQuasitriangularStar R)
    (hv : ∀ x, Commute v x) (w : unitary H) (hS : antipode k (w : H) = star (w : H)) :
    ∃ e : StarTwistEquiv R v R v, (∀ x, e.toAlgEquiv x = (w : H) * x * star (w : H)) ∧
      e.twist = comul (R := k) (w : H) * (star (w : H) ⊗ₜ[k] star (w : H)) :=
  ⟨starTwistEquivConj hR hv w hS, fun _ => rfl, rfl⟩

end ConjugationTwist

/-! ### Laws of twist equivalence

Let `(ι, F)` be a twist equivalence from `(H, R, v)` to `(H', R', v')`: a `*`-isomorphism
`ι : H → H'` and a unitary `F` of `H' ⊗ H'`, for the flipped `*` of the tensor square, with
`F (ι ⊗ ι)(Δ x) = Δ'(ι x) F` and `F₂₁ (ι ⊗ ι)(R) = R' F`. Twist equivalences can be inverted, with
twist `(ι⁻¹ ⊗ ι⁻¹)(F⁻¹)`, and composed, with twist `F₂ (ι₂ ⊗ ι₂)(F₁)`; they carry the intertwining
law of the R-matrix back; and in a Hopf `*`-algebra the antipode is a `*`-map as soon as the counit
and the coproduct are. -/

section ConjugationTwistX

section Flip

variable {k H H' H'' : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring H']
  [HopfAlgebra k H'] [Ring H''] [HopfAlgebra k H'']

/-- Applying an algebra map to both legs commutes with the flip of the legs. -/
theorem tensorComm_map (f : H →ₐ[k] H') (z : H ⊗[k] H) :
    TensorProduct.comm k H' H' (Algebra.TensorProduct.map f f z) =
      Algebra.TensorProduct.map f f (TensorProduct.comm k H H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Applying an isomorphism and then its inverse to both legs is the identity. -/
theorem tensorMap_symm_map (f : H ≃ₐ[k] H') (z : H ⊗[k] H) :
    Algebra.TensorProduct.map f.symm.toAlgHom f.symm.toAlgHom
      (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Applying a composite of isomorphisms to both legs. -/
theorem tensorMap_trans (f : H ≃ₐ[k] H') (g : H' ≃ₐ[k] H'') (z : H ⊗[k] H) :
    Algebra.TensorProduct.map (f.trans g).toAlgHom (f.trans g).toAlgHom z =
      Algebra.TensorProduct.map g.toAlgHom g.toAlgHom
        (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

variable [StarRing k] [StarRing H] [StarModule k H] [StarRing H'] [StarModule k H']

/-- The flipped `*` of `H ⊗ H` is additive. -/
theorem tensorStar_add (x y : H ⊗[k] H) : tensorStar (x + y) = tensorStar x + tensorStar y := by
  simp [tensorStar]

/-- The flipped `*` of `H ⊗ H` is an involution. -/
theorem tensorStar_tensorStar (z : H ⊗[k] H) : tensorStar (tensorStar z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp [tensorStar]
  | tmul a b => simp [tensorStar]
  | add a b ha hb => rw [tensorStar_add, tensorStar_add, ha, hb]

/-- Applying a `*`-preserving algebra map to both legs commutes with the flipped `*`. -/
theorem tensorStar_map (f : H →ₐ[k] H') (hf : ∀ x, f (star x) = star (f x)) (z : H ⊗[k] H) :
    tensorStar (Algebra.TensorProduct.map f f z) =
      Algebra.TensorProduct.map f f (tensorStar z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [tensorStar]
  | tmul a b => simp [tensorStar, hf]
  | add a b ha hb => rw [map_add, tensorStar_add, ha, hb, tensorStar_add, map_add]

end Flip

open WithConv in
/-- If the counit of a Hopf algebra with a `*` is a `*`-map and the coproduct satisfies
`Δ(x*) = (Δ x)*` for the flipped `*` of `H ⊗ H`, `(a ⊗ b)* = b* ⊗ a*`, then the antipode is a
`*`-map, `S(x*) = S(x)*`: the map `x ↦ S(x*)*` is a convolution inverse of the identity, so it
is the antipode. -/
theorem antipode_star_of_counit_star_of_comul_star {k H : Type*} [CommRing k] [Ring H]
    [HopfAlgebra k H] [StarRing k] [StarRing H] [StarModule k H]
    (hε : ∀ x : H, counit (R := k) (star x) = star (counit (R := k) x))
    (hΔ : ∀ x : H, comul (R := k) (star x) = tensorStar (comul (R := k) x)) (x : H) :
    antipode k (star x) = star (antipode k x) := by
  let S' : H →ₗ[k] H :=
    { toFun := fun y => star (antipode k (star y))
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp [star_smul] }
  have h : toConv S' * toConv (LinearMap.id : H →ₗ[k] H) = 1 := by
    ext c
    rw [(ℛ k c).convMul_apply]
    have e1 : comul (R := k) (star c) =
        ∑ i ∈ (ℛ k c).index, star ((ℛ k c).right i) ⊗ₜ[k] star ((ℛ k c).left i) := by
      rw [hΔ, ← (ℛ k c).eq]
      simp [tensorStar, star_sum, TensorProduct.star_tmul]
    have e2 := mul_antipode_lTensor_comul_apply (R := k) (star c)
    rw [e1, hε] at e2
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply] at e2
    have e3 := congrArg star e2
    simp only [star_sum, star_mul, star_star] at e3
    rw [← algebraMap_star_comm, star_star] at e3
    simpa [S'] using e3
  have hS : S' = antipode k :=
    WithConv.toConv_injective (left_inv_eq_right_inv h LinearMap.id_mul_antipode)
  have h2 : S' (star x) = antipode k (star x) := by rw [hS]
  have h3 : S' (star x) = star (antipode k x) := by simp [S']
  rw [← h2, h3]

/-- **The antipode clause follows from the flip.** In a Hopf `*`-algebra the conditions on the
counit and on the coproduct, `ε(ξ*) = ε(ξ)*` and `Δ(ξ*) = Δ(ξ)*` with `(a ⊗ b)* = b* ⊗ a*`, give
`S(ξ*) = S(ξ)*`. So `R` makes `H` a quasitriangular Hopf `*`-algebra as soon as it is an R-matrix,
the counit and the coproduct are `*`-maps in this flipped sense, and `R* = R⁻¹`.
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangularStar_iff_counit_comul {k H : Type*} [CommRing k] [Ring H]
    [HopfAlgebra k H] [StarRing k] [StarRing H] [StarModule k H] {R : H ⊗[k] H} :
    IsQuasitriangularStar R ↔ IsQuasitriangular R ∧
      (∀ x : H, counit (R := k) (star x) = star (counit (R := k) x)) ∧
      (∀ x : H, comul (R := k) (star x) = tensorStar (comul (R := k) x)) ∧
      tensorStar R * R = 1 :=
  ⟨fun h => ⟨h.isQuasitriangular, h.counit_star, h.comul_star, h.tensorStar_mul_self⟩,
    fun ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2, h3, antipode_star_of_counit_star_of_comul_star h2 h3, h4⟩⟩

variable {k H H' H'' : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [StarRing k] [StarRing H]
  [Ring H'] [HopfAlgebra k H'] [StarRing H'] [StarModule k H']
  [Ring H''] [HopfAlgebra k H''] [StarRing H''] [StarModule k H'']
  {R : H ⊗[k] H} {v : H} {R' : H' ⊗[k] H'} {v' : H'} {R'' : H'' ⊗[k] H''} {v'' : H''}

/-- **A twist carries the intertwining law back.** If `(ι, F)` is a twist equivalence from
`(H, R)` to `(H', R')` and `R'` intertwines the coproduct of `H'` with its opposite,
`Δ'ᵒᵖ(y) R' = R' Δ'(y)`, then `R` intertwines the coproduct of `H` with its opposite,
`Δᵒᵖ(x) R = R Δ(x)`. The proof needs clause (3), `F (ι ⊗ ι)(Δ x) = Δ'(ι x) F`, and clause (4),
`F₂₁ (ι ⊗ ι)(R) = R' F`, with these sides and this flip.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem starTwistEquiv_comul_op (e : StarTwistEquiv R v R' v')
    (h' : ∀ y : H', TensorProduct.comm k H' H' (comul (R := k) y) * R' = R' * comul (R := k) y)
    (x : H) : TensorProduct.comm k H H (comul (R := k) x) * R = R * comul (R := k) x := by
  have hinj : Function.Injective
      (Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom) :=
    Function.LeftInverse.injective (tensorMap_symm_map e.toAlgEquiv)
  have hF : IsUnit (TensorProduct.comm k H' H' e.twist) :=
    (isUnit_iff_exists.mpr ⟨tensorStar e.twist, e.twist_mul_tensorStar,
      e.tensorStar_twist_mul⟩).map (Algebra.TensorProduct.comm k H' H')
  apply hinj
  rw [map_mul, map_mul, ← tensorComm_map]
  apply hF.mul_left_cancel
  rw [← mul_assoc, ← tensorComm_mul, e.comul_apply, tensorComm_mul, mul_assoc, e.map_rMatrix,
    ← mul_assoc, h', mul_assoc, ← e.comul_apply, ← mul_assoc, ← e.map_rMatrix, mul_assoc]

variable [StarModule k H]

/-- The inverse of a twist equivalence `(ι, F)`: the isomorphism `ι⁻¹` with the twist
`(ι⁻¹ ⊗ ι⁻¹)(F⁻¹)`, where `F⁻¹ = F*` for the flipped `*`. -/
noncomputable def starTwistEquivSymm (e : StarTwistEquiv R v R' v') : StarTwistEquiv R' v' R v where
  toAlgEquiv := e.toAlgEquiv.symm
  map_star y := by
    apply e.toAlgEquiv.injective
    rw [e.map_star, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  twist := Algebra.TensorProduct.map e.toAlgEquiv.symm.toAlgHom e.toAlgEquiv.symm.toAlgHom
    (tensorStar e.twist)
  tensorStar_twist_mul := by
    have hs : ∀ y, e.toAlgEquiv.symm.toAlgHom (star y) = star (e.toAlgEquiv.symm.toAlgHom y) :=
      fun y => e.toAlgEquiv.injective <| by
        change e.toAlgEquiv (e.toAlgEquiv.symm (star y)) =
          e.toAlgEquiv (star (e.toAlgEquiv.symm y))
        rw [e.map_star, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rw [tensorStar_map _ hs, tensorStar_tensorStar, ← map_mul, e.twist_mul_tensorStar, map_one]
  twist_mul_tensorStar := by
    have hs : ∀ y, e.toAlgEquiv.symm.toAlgHom (star y) = star (e.toAlgEquiv.symm.toAlgHom y) :=
      fun y => e.toAlgEquiv.injective <| by
        change e.toAlgEquiv (e.toAlgEquiv.symm (star y)) =
          e.toAlgEquiv (star (e.toAlgEquiv.symm y))
        rw [e.map_star, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rw [tensorStar_map _ hs, tensorStar_tensorStar, ← map_mul, e.tensorStar_twist_mul, map_one]
  counit_apply y := by rw [← e.counit_apply, AlgEquiv.apply_symm_apply]
  antipode_apply y := by
    apply e.toAlgEquiv.injective
    rw [e.antipode_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  comul_apply y := by
    have h3 := e.comul_apply (e.toAlgEquiv.symm y)
    rw [AlgEquiv.apply_symm_apply] at h3
    have key : tensorStar e.twist * comul (R := k) y =
        Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom
          (comul (R := k) (e.toAlgEquiv.symm y)) * tensorStar e.twist := by
      calc tensorStar e.twist * comul (R := k) y
          = tensorStar e.twist * (comul (R := k) y * e.twist) * tensorStar e.twist := by
            rw [mul_assoc, mul_assoc, e.twist_mul_tensorStar, mul_one]
        _ = _ := by rw [← h3, ← mul_assoc, e.tensorStar_twist_mul, one_mul]
    rw [← map_mul, key, map_mul, tensorMap_symm_map]
  map_rMatrix := by
    have hc : TensorProduct.comm k H' H' (tensorStar e.twist) *
        TensorProduct.comm k H' H' e.twist = 1 := by
      rw [← tensorComm_mul, e.tensorStar_twist_mul]
      exact map_one (Algebra.TensorProduct.comm k H' H')
    have key : TensorProduct.comm k H' H' (tensorStar e.twist) * R' =
        Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom R *
          tensorStar e.twist := by
      calc TensorProduct.comm k H' H' (tensorStar e.twist) * R'
          = TensorProduct.comm k H' H' (tensorStar e.twist) * (R' * e.twist) *
              tensorStar e.twist := by
            rw [mul_assoc, mul_assoc, e.twist_mul_tensorStar, mul_one]
        _ = _ := by rw [← e.map_rMatrix, ← mul_assoc, hc, one_mul]
    rw [tensorComm_map, ← map_mul, key, map_mul, tensorMap_symm_map]
  map_ribbon := by rw [AlgEquiv.symm_apply_eq]; exact e.map_ribbon.symm

/-- **Twist equivalence is symmetric.** A twist equivalence `(ι, F)` from `(H, R, v)` to
`(H', R', v')` has an inverse from `(H', R', v')` to `(H, R, v)`: the isomorphism `ι⁻¹` with the
twist `(ι⁻¹ ⊗ ι⁻¹)(F*)`, where `F* = F⁻¹`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem exists_starTwistEquiv_symm (e : StarTwistEquiv R v R' v') :
    ∃ e' : StarTwistEquiv R' v' R v, e'.toAlgEquiv = e.toAlgEquiv.symm ∧
      e'.twist = Algebra.TensorProduct.map e.toAlgEquiv.symm.toAlgHom
        e.toAlgEquiv.symm.toAlgHom (tensorStar e.twist) :=
  ⟨starTwistEquivSymm e, rfl, rfl⟩

omit [StarModule k H] in
/-- The composite of two twist equivalences `(ι₁, F₁)` and `(ι₂, F₂)`: the isomorphism
`ι₂ ∘ ι₁` with the twist `F₂ (ι₂ ⊗ ι₂)(F₁)`. -/
noncomputable def starTwistEquivTrans (e₁ : StarTwistEquiv R v R' v')
    (e₂ : StarTwistEquiv R' v' R'' v'') : StarTwistEquiv R v R'' v'' where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  map_star x := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, e₁.map_star, e₂.map_star]
  twist := e₂.twist *
    Algebra.TensorProduct.map e₂.toAlgEquiv.toAlgHom e₂.toAlgEquiv.toAlgHom e₁.twist
  tensorStar_twist_mul := by
    rw [tensorStar_mul_rev, tensorStar_map _ e₂.map_star, mul_assoc,
      ← mul_assoc (tensorStar e₂.twist), e₂.tensorStar_twist_mul, one_mul, ← map_mul,
      e₁.tensorStar_twist_mul, map_one]
  twist_mul_tensorStar := by
    rw [tensorStar_mul_rev, tensorStar_map _ e₂.map_star, mul_assoc,
      ← mul_assoc (Algebra.TensorProduct.map _ _ e₁.twist), ← map_mul,
      e₁.twist_mul_tensorStar, map_one, one_mul, e₂.twist_mul_tensorStar]
  counit_apply x := by rw [AlgEquiv.trans_apply, e₂.counit_apply, e₁.counit_apply]
  antipode_apply x := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, e₁.antipode_apply, e₂.antipode_apply]
  comul_apply x := by
    rw [tensorMap_trans, mul_assoc, ← map_mul, e₁.comul_apply, map_mul, ← mul_assoc,
      e₂.comul_apply, mul_assoc, AlgEquiv.trans_apply]
  map_rMatrix := by
    rw [tensorMap_trans, tensorComm_mul, tensorComm_map, mul_assoc, ← map_mul, e₁.map_rMatrix,
      map_mul, ← mul_assoc, e₂.map_rMatrix, mul_assoc]
  map_ribbon := by rw [AlgEquiv.trans_apply, e₁.map_ribbon, e₂.map_ribbon]

omit [StarModule k H] in
/-- **Twist equivalence is transitive.** Twist equivalences `(ι₁, F₁)` from `(H, R, v)` to
`(H', R', v')` and `(ι₂, F₂)` from `(H', R', v')` to `(H'', R'', v'')` compose to one from
`(H, R, v)` to `(H'', R'', v'')`: the isomorphism `ι₂ ∘ ι₁` with the twist `F₂ (ι₂ ⊗ ι₂)(F₁)`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem exists_starTwistEquiv_trans (e₁ : StarTwistEquiv R v R' v')
    (e₂ : StarTwistEquiv R' v' R'' v'') :
    ∃ e : StarTwistEquiv R v R'' v'', e.toAlgEquiv = e₁.toAlgEquiv.trans e₂.toAlgEquiv ∧
      e.twist = e₂.twist * Algebra.TensorProduct.map e₂.toAlgEquiv.toAlgHom
        e₂.toAlgEquiv.toAlgHom e₁.twist :=
  ⟨starTwistEquivTrans e₁ e₂, rfl, rfl⟩

end ConjugationTwistX

section NoncommutativeGroupAlgebra

open MonoidAlgebra

variable (G : Type*) [Group G]

/-- The `*` of `ℂ[G]` for an arbitrary group `G`: conjugate the coefficients and invert the group
elements, `(∑ c_g g)* = ∑ conj(c_g) g⁻¹`; it reverses products. -/
noncomputable def groupStar (x : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  mapDomain (fun g => g⁻¹) (mapRingHom G (starRingEnd ℂ) x)

variable {G}

/-- The `*` on a single term: `(c g)* = conj(c) g⁻¹`. -/
theorem groupStar_single (g : G) (c : ℂ) : groupStar G (single g c) = single g⁻¹ (star c) := by
  simp [groupStar]

/-- The `*` of `ℂ[G]` is additive. -/
theorem groupStar_add (x y : MonoidAlgebra ℂ G) :
    groupStar G (x + y) = groupStar G x + groupStar G y := by
  simp [groupStar, mapDomain_add]

/-- The `*` of `ℂ[G]` sends `0` to `0`. -/
theorem groupStar_zero : groupStar G (0 : MonoidAlgebra ℂ G) = 0 := by
  simp [groupStar]

/-- The `*` of `ℂ[G]` reverses products: `(x y)* = y* x*`. -/
theorem groupStar_mul (x y : MonoidAlgebra ℂ G) :
    groupStar G (x * y) = groupStar G y * groupStar G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [groupStar_zero]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, groupStar_add, h₁, h₂, groupStar_add, mul_add]
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [groupStar_zero]
    | add y₁ y₂ h₁ h₂ => rw [mul_add, groupStar_add, h₁, h₂, groupStar_add, add_mul]
    | single h b =>
      rw [single_mul_single, groupStar_single, groupStar_single, groupStar_single,
        single_mul_single, mul_inv_rev, star_mul', mul_comm (star a)]

/-- The `*` of `ℂ[G]` is an involution. -/
theorem groupStar_groupStar (x : MonoidAlgebra ℂ G) : groupStar G (groupStar G x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [groupStar_zero]
  | add x y hx hy => rw [groupStar_add, groupStar_add, hx, hy]
  | single g c => rw [groupStar_single, groupStar_single, inv_inv, star_star]

/-- On a commutative group this is the `*` of the earlier tests (`groupAlgebraStar`). -/
theorem groupStar_eq_groupAlgebraStar {A : Type*} [CommGroup A] (x : MonoidAlgebra ℂ A) :
    groupStar A x = groupAlgebraStar A x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [groupStar_zero, map_zero]
  | add x y hx hy => rw [groupStar_add, hx, hy, map_add]
  | single g c => rw [groupStar_single, groupAlgebraStar_single]

/-- `ℂ[G]` is a `*`-ring under `(∑ c_g g)* = ∑ conj(c_g) g⁻¹`, for any group `G`. -/
noncomputable local instance groupStarRing : StarRing (MonoidAlgebra ℂ G) where
  star := groupStar G
  star_involutive := groupStar_groupStar
  star_mul := groupStar_mul
  star_add := groupStar_add

/-- The `*` of `ℂ[G]` on a single term, for the `*`-ring structure. -/
theorem star_single_eq (g : G) (c : ℂ) : star (single g c) = single g⁻¹ (star c) :=
  groupStar_single g c

/-- The `*` of `ℂ[G]` is conjugate-linear. -/
local instance groupStarModule : StarModule ℂ (MonoidAlgebra ℂ G) where
  star_smul r x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, star_add, hx, hy, star_add, smul_add]
    | single g c => rw [smul_single', star_single_eq, star_single_eq, smul_single', star_mul']

/-- For any group `G`, commutative or not, `(ℂ[G], 1 ⊗ 1)` with the flipped `*` on `ℂ[G] ⊗ ℂ[G]`
is a quasitriangular Hopf `*`-algebra.
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangularStar_groupAlgebra_of_group :
    IsQuasitriangularStar (1 : MonoidAlgebra ℂ G ⊗[ℂ] MonoidAlgebra ℂ G) where
  isQuasitriangular :=
    { isUnit := isUnit_one
      comul_op h := by rw [Coalgebra.comm_comul, mul_one, one_mul]
      comul_left := by simp only [map_one, mul_one]
      comul_right := by simp only [map_one, mul_one] }
  counit_star x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | single g c => rw [star_single_eq, counit_single, counit_single]; rfl
  comul_star x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [tensorStar]
    | add x y hx hy => simp only [star_add, map_add, hx, hy, tensorStar]
    | single g c =>
      rw [star_single_eq, groupAlgebra_comul_single, groupAlgebra_comul_single,
        tensorStar_tmul, star_single_eq, star_single_eq, star_one]
      rw [show single g⁻¹ (star c) = star c • (single g⁻¹ 1 : MonoidAlgebra ℂ G) by
        rw [smul_single', mul_one]]
      rw [TensorProduct.smul_tmul]
  antipode_star x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | single g c => simp [star_single_eq]
  tensorStar_mul_self := by
    rw [Algebra.TensorProduct.one_def, tensorStar_tmul, star_one, ← Algebra.TensorProduct.one_def,
      mul_one]

namespace ConjugationTwistModel

/-- The group `S₃ × ℤ/2`, with `S₃` the dihedral group of order 6 and `ℤ/2 = {±1}`. -/
abbrev Grp := DihedralGroup 3 × ℤˣ

/-- Its group algebra. -/
abbrev Alg := MonoidAlgebra ℂ Grp

/-- The central involution `z = (1, -1)`. -/
abbrev gz : Grp := (1, -1)

/-- The rotation `c = (r, 1)` of order 3. -/
abbrev gc : Grp := (DihedralGroup.r 1, 1)

/-- The reflection `t = (s, 1)`. -/
abbrev gt : Grp := (DihedralGroup.sr 0, 1)

/-- The unitary `w = p + (1 - p) c`, with `p = (1 + z)/2` the central projection. -/
noncomputable def w : Alg := (2⁻¹ : ℂ) • (1 + single gz 1 + single gc 1 - single (gz * gc) 1)

/-- `w* = p + (1 - p) c⁻¹`. -/
theorem star_w : star w = (2⁻¹ : ℂ) • (1 + single gz 1 + single gc⁻¹ 1 - single (gz * gc⁻¹) 1) := by
  rw [w, star_smul, star_sub, star_add, star_add, star_one, star_single_eq, star_single_eq,
    star_single_eq, star_one, show (gz : Grp)⁻¹ = gz by decide,
    show (gz * gc : Grp)⁻¹ = gz * gc⁻¹ by decide]
  simp

/-- `w w* = 1`. -/
theorem w_mul_star : w * star w = 1 := by
  rw [star_w, w]
  ext g
  fin_cases g <;> simp +decide [single_mul_single, mul_add, add_mul, mul_sub, sub_mul,
    MonoidAlgebra.one_def, Finsupp.single_apply]
  norm_num

/-- `w* w = 1`. -/
theorem star_mul_w : star w * w = 1 := by
  rw [star_w, w]
  ext g
  fin_cases g <;> simp +decide [single_mul_single, mul_add, add_mul, mul_sub, sub_mul,
    MonoidAlgebra.one_def, Finsupp.single_apply]
  norm_num

/-- `w` is unitary. -/
noncomputable def wUnitary : unitary Alg := ⟨w, Unitary.mem_iff.mpr ⟨star_mul_w, w_mul_star⟩⟩

/-- `S(w) = w*`: the coefficients of `w` are real. -/
theorem antipode_w : antipode ℂ w = star w := by
  rw [star_w, w]
  simp [MonoidAlgebra.one_def]

/-- **Inhabitant on a non-commutative algebra.** On `ℂ[S₃ × ℤ/2]` with `R = 1 ⊗ 1`, `v = 1`, the
conjugation `ι(x) = w x w*` by the unitary `w = p + (1 - p) c` (not a group element, not central)
is a twist equivalence with twist `F = Δ(w) (w* ⊗ w*)`. Here `ι` is not a coalgebra map and `F` does
not commute with `Δ(ℂ[G])` (`comul_conj_ne`, `twist_mul_comul_ne`), so clause (3)
`(ι ⊗ ι)(Δ ξ) = F⁻¹ Δ(ι ξ) F` is tested with its orientation (`conj_reversed_ne`).
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem exists_starTwistEquiv_conj :
    ∃ e : StarTwistEquiv (1 : Alg ⊗[ℂ] Alg) 1 (1 : Alg ⊗[ℂ] Alg) 1,
      (∀ x, e.toAlgEquiv x = w * x * star w) ∧
        e.twist = comul (R := ℂ) w * (star w ⊗ₜ[ℂ] star w) :=
  exists_starTwistEquiv_of_unitary isQuasitriangularStar_groupAlgebra_of_group
    (fun x => Commute.one_left x) wUnitary antipode_w

/-- The character `χ(g, ε) = ε` of `S₃ × ℤ/2`, extended to `ℂ[S₃ × ℤ/2]`. -/
noncomputable def chi : Alg →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ Grp ((Units.coeHom ℂ).comp
    ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp (MonoidHom.snd (DihedralGroup 3) ℤˣ)))

/-- `χ` on a single term: `χ(c (g, ε)) = c ε`. -/
theorem chi_single (g : Grp) (c : ℂ) : chi (single g c) = c * ((g.2 : ℤ) : ℂ) := by
  simp [chi, lift_single]

/-- The algebra map `χ ⊗ id : ℂ[G] ⊗ ℂ[G] → ℂ[G]`. -/
noncomputable def chiLeft : Alg ⊗[ℂ] Alg →ₐ[ℂ] Alg :=
  (Algebra.TensorProduct.lid ℂ Alg).toAlgHom.comp
    (Algebra.TensorProduct.map chi (AlgHom.id ℂ Alg))

/-- `(χ ⊗ id)(a ⊗ b) = χ(a) b`. -/
theorem chiLeft_tmul (a b : Alg) : chiLeft (a ⊗ₜ[ℂ] b) = chi a • b := by
  simp [chiLeft]

/-- `(χ ⊗ id)(Δ (c g)) = χ(g) c g`. -/
theorem chiLeft_comul_single (g : Grp) (c : ℂ) :
    chiLeft (comul (R := ℂ) (single g c)) = ((g.2 : ℤ) : ℂ) • single g c := by
  rw [groupAlgebra_comul_single, chiLeft_tmul, chi_single, one_mul]

/-- `χ(w) = 1`. -/
theorem chi_w : chi w = 1 := by
  simp [w, chi_single, MonoidAlgebra.one_def]
  norm_num

/-- `χ(w*) = 1`. -/
theorem chi_star_w : chi (star w) = 1 := by
  simp [star_w, chi_single, MonoidAlgebra.one_def]
  norm_num

/-- `(χ ⊗ id)(Δ w) = (1 - p) + p c`. -/
theorem chiLeft_comul_w : chiLeft (comul (R := ℂ) w) =
    (2⁻¹ : ℂ) • (1 - single gz 1 + single gc 1 + single (gz * gc) 1) := by
  simp only [w, map_smul, map_add, map_sub, MonoidAlgebra.one_def, chiLeft_comul_single]
  ext g
  fin_cases g <;> simp +decide [Finsupp.single_apply]

/-- `(χ ⊗ id)(Δ w*) = (1 - p) + p c⁻¹`. -/
theorem chiLeft_comul_star_w : chiLeft (comul (R := ℂ) (star w)) =
    (2⁻¹ : ℂ) • (1 - single gz 1 + single gc⁻¹ 1 + single (gz * gc⁻¹) 1) := by
  simp only [star_w, map_smul, map_add, map_sub, MonoidAlgebra.one_def, chiLeft_comul_single]
  ext g
  fin_cases g <;> simp +decide [Finsupp.single_apply]

/-- `(χ ⊗ id)(F) = (1 - p) c⁻¹ + p c` for the twist `F = Δ(w) (w* ⊗ w*)`. -/
theorem chiLeft_twist : chiLeft (comul (R := ℂ) w) * chiLeft (star w ⊗ₜ[ℂ] star w) =
    (2⁻¹ : ℂ) • (single gc⁻¹ 1 - single (gz * gc⁻¹) 1 + single gc 1 + single (gz * gc) 1) := by
  rw [chiLeft_comul_w, chiLeft_tmul, chi_star_w, one_smul, star_w]
  ext g
  fin_cases g <;> simp +decide [single_mul_single, mul_add, add_mul, mul_sub, sub_mul,
    MonoidAlgebra.one_def, Finsupp.single_apply]
  all_goals norm_num

/-- `ι(t) = w t w* = p t + (1 - p) c t c⁻¹`. -/
theorem conj_single_gt : w * single gt 1 * star w =
    (2⁻¹ : ℂ) • (single gt 1 + single (gz * gt) 1 + single (gc * gt * gc⁻¹) 1 -
      single (gz * (gc * gt * gc⁻¹)) 1) := by
  rw [star_w, w]
  ext g
  fin_cases g <;> simp +decide [single_mul_single, mul_add, add_mul, mul_sub, sub_mul,
    MonoidAlgebra.one_def, Finsupp.single_apply]
  all_goals norm_num

/-- **Not a coalgebra map.** The conjugation `ι` of `exists_starTwistEquiv_conj` does not commute
with the coproduct: `(ι ⊗ ι)(Δ t) ≠ Δ(ι t)` for the reflection `t`; the twist is needed.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem comul_conj_ne (e : StarTwistEquiv (1 : Alg ⊗[ℂ] Alg) 1 (1 : Alg ⊗[ℂ] Alg) 1)
    (he : ∀ x, e.toAlgEquiv x = w * x * star w) :
    Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom
        (comul (R := ℂ) (single gt 1)) ≠ comul (R := ℂ) (e.toAlgEquiv (single gt 1)) := by
  intro h
  have h1 := congrArg chiLeft h
  rw [groupAlgebra_comul_single, Algebra.TensorProduct.map_tmul] at h1
  change chiLeft (e.toAlgEquiv (single gt 1) ⊗ₜ[ℂ] e.toAlgEquiv (single gt 1)) = _ at h1
  rw [he, chiLeft_tmul] at h1
  simp only [Bialgebra.comul_mul, map_mul] at h1
  rw [chiLeft_comul_w, chiLeft_comul_star_w, chiLeft_comul_single, chi_w, chi_star_w, chi_single,
    conj_single_gt] at h1
  have h2 := congrArg (fun x : Alg => x.coeff (gz * gt)) h1
  simp +decide [single_mul_single, mul_add, add_mul, mul_sub, sub_mul,
    MonoidAlgebra.one_def] at h2
  norm_num at h2

/-- **The twist is not central.** The twist `F = Δ(w) (w* ⊗ w*)` does not commute with `Δ(t)`, so
`F⁻¹ Δ(·) F` and `F Δ(·) F⁻¹` differ on `ℂ[S₃ × ℤ/2]`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem twist_mul_comul_ne (e : StarTwistEquiv (1 : Alg ⊗[ℂ] Alg) 1 (1 : Alg ⊗[ℂ] Alg) 1)
    (ht : e.twist = comul (R := ℂ) w * (star w ⊗ₜ[ℂ] star w)) :
    e.twist * comul (R := ℂ) (single gt 1) ≠ comul (R := ℂ) (single gt 1) * e.twist := by
  intro h
  have h1 := congrArg chiLeft h
  rw [ht] at h1
  simp only [map_mul] at h1
  rw [chiLeft_twist, chiLeft_comul_single] at h1
  have h2 := congrArg (fun x : Alg => x.coeff (gz * gc * gt)) h1
  simp +decide [single_mul_single, mul_add, add_mul, mul_sub, sub_mul] at h2
  norm_num at h2

/-- **Orientation of clause (3).** For the twist equivalence of `exists_starTwistEquiv_conj` the
reversed relation `(ι ⊗ ι)(Δ t) F = F Δ(ι t)`, that is `(ι ⊗ ι)(Δ t) = F Δ(ι t) F⁻¹`, fails.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem conj_reversed_ne (e : StarTwistEquiv (1 : Alg ⊗[ℂ] Alg) 1 (1 : Alg ⊗[ℂ] Alg) 1)
    (he : ∀ x, e.toAlgEquiv x = w * x * star w)
    (ht : e.twist = comul (R := ℂ) w * (star w ⊗ₜ[ℂ] star w)) :
    Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom
        (comul (R := ℂ) (single gt 1)) * e.twist ≠
      e.twist * comul (R := ℂ) (e.toAlgEquiv (single gt 1)) := by
  intro h
  have h1 := congrArg chiLeft h
  rw [groupAlgebra_comul_single, Algebra.TensorProduct.map_tmul] at h1
  change chiLeft (e.toAlgEquiv (single gt 1) ⊗ₜ[ℂ] e.toAlgEquiv (single gt 1) * e.twist) = _ at h1
  rw [he, ht] at h1
  simp only [Bialgebra.comul_mul, map_mul] at h1
  rw [chiLeft_twist, chiLeft_tmul, chiLeft_comul_w, chiLeft_comul_star_w, chiLeft_comul_single,
    map_mul, map_mul, chi_w, chi_star_w, chi_single, conj_single_gt] at h1
  have h2 := congrArg (fun x : Alg => x.coeff (gz * gc⁻¹ * gt)) h1
  simp +decide [single_mul_single, mul_add, add_mul, mul_sub, sub_mul,
    MonoidAlgebra.one_def, Finsupp.single_apply] at h2
  norm_num at h2

end ConjugationTwistModel

end NoncommutativeGroupAlgebra

/-! ### A model that is not cocommutative

Sweedler's four-dimensional Hopf algebra over the field with five elements, with the trivial
involution of the scalars and `g* = g`, `x* = 2 g x` (`Hopf.Sweedler.starRing`). It is neither
commutative nor cocommutative, so the flip in the clause `Δ(ξ*) = Δ(ξ)*` is tested on it. Over
`ℂ` with the complex conjugation this algebra has no such `*`: the adjoint of `x` would be
`c g x + d (1 - g)`, and the adjoint of that has the coordinate `-|c|²` along `x`.
-/

namespace SweedlerStarModel

open Hopf.Sweedler

attribute [local instance] Hopf.Sweedler.trivialStarRing Hopf.Sweedler.starRing
  Hopf.Sweedler.starModule

/-- Sweedler's Hopf algebra over the field with five elements, with `g* = g` and `x* = 2 g x`,
and its triangular structure `R₀ = 3 (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` form a quasitriangular Hopf
`*`-algebra.
Catalogue: qt-def-hopf-algebra. -/
theorem isQuasitriangularStar_sweedler : IsQuasitriangularStar (rMatrix (3 : ZMod 5) 0) where
  isQuasitriangular := isQuasitriangular_iff_isUniversalRMatrix.2
    (isTriangular_rMatrix (by decide) 0).toIsUniversalRMatrix
  counit_star := Hopf.Sweedler.counit_star
  comul_star := Hopf.Sweedler.comul_star
  antipode_star := Hopf.Sweedler.antipode_star
  tensorStar_mul_self := comm_star_rMatrix_mul

/-- **The flip of the coproduct clause.** On the model of `isQuasitriangularStar_sweedler` the
coproduct of `x* = 2 g x` is `2 (g x ⊗ 1 + g ⊗ g x)`, the flipped adjoint of
`Δ x = x ⊗ g + 1 ⊗ x`. It is not the adjoint `2 (g x ⊗ g + 1 ⊗ g x)` that keeps the order of the
factors: the clause `Δ(ξ*) = Δ(ξ)*` read without the flip fails on this model, whose coproduct
is not cocommutative.
Catalogue: qt-def-hopf-algebra. -/
theorem star_comul_sweedler_x_ne :
    comul (R := ZMod 5) (star (x : Hopf.Sweedler (ZMod 5))) =
        (2 : ZMod 5) • (gx ⊗ₜ[ZMod 5] 1 + g ⊗ₜ[ZMod 5] gx) ∧
      star (comul (R := ZMod 5) (x : Hopf.Sweedler (ZMod 5))) ≠ comul (R := ZMod 5) (star x) ∧
      TensorProduct.comm (ZMod 5) _ _ (comul (R := ZMod 5) (x : Hopf.Sweedler (ZMod 5))) ≠
        comul (R := ZMod 5) x :=
  ⟨comul_star_x, star_comul_x_ne, comm_comul_x_ne (by decide)⟩

/-- The other triangular structures `R_a`, `a ≠ 0`, of Sweedler's Hopf algebra are R-matrices
that are not unitary for this `*`: `(H, R_a)` is quasitriangular, and it is not a quasitriangular
Hopf `*`-algebra.
Catalogue: qt-def-hopf-algebra. -/
theorem not_isQuasitriangularStar_sweedler {a : ZMod 5} (ha : a ≠ 0) :
    IsQuasitriangular (rMatrix (3 : ZMod 5) a) ∧ ¬ IsQuasitriangularStar (rMatrix (3 : ZMod 5) a) :=
  ⟨isQuasitriangular_iff_isUniversalRMatrix.2
    (isTriangular_rMatrix (by decide) a).toIsUniversalRMatrix,
    fun h => ha (eq_zero_of_comm_star_rMatrix_mul h.tensorStar_mul_self)⟩

/-- On this model `1` is a ribbon `*`-element for `R₀`: a ribbon Hopf `*`-algebra that is not
cocommutative.
Catalogue: qt-def-ribbon-element. -/
theorem isRibbonStar_sweedler : IsRibbonStar (rMatrix (3 : ZMod 5) 0) 1 :=
  isRibbonStar_iff_isRibbonElement.2 ⟨isQuasitriangularStar_sweedler,
    Hopf.isRibbonElement_one_iff.mpr (isTriangular_rMatrix (by decide) 0), by
      rw [star_one, one_mul]⟩

end SweedlerStarModel

/-! ### Structures that are not twist equivalent -/

section NotTwistEquivalent

open MonoidAlgebra GroupAlgebraModel

attribute [local instance] groupAlgebraStarRing groupAlgebraStarModule

/-- On `ℂ[ℤ/2]` with `R = 1 ⊗ 1` both `1` and the generator `g` are ribbon `*`-elements, and
the two ribbon Hopf `*`-algebras are not twist equivalent: an isomorphism sends `1` to `1`, while
clause (5) asks for `ι(v) = v'`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem isEmpty_starTwistEquiv_one_gen2 :
    IsRibbonStar (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) ⊗[ℂ]
        MonoidAlgebra ℂ (Multiplicative (ZMod 2))) 1 ∧
      IsRibbonStar (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) ⊗[ℂ]
        MonoidAlgebra ℂ (Multiplicative (ZMod 2))) (single gen2 1) ∧
      IsEmpty (StarTwistEquiv (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) ⊗[ℂ]
        MonoidAlgebra ℂ (Multiplicative (ZMod 2))) 1
        (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) ⊗[ℂ]
          MonoidAlgebra ℂ (Multiplicative (ZMod 2))) (single gen2 1)) :=
  ⟨isRibbonStar_one isQuasitriangularStar_groupAlgebra, isRibbonStar_gen2,
    ⟨fun e => gen_ne_one (by rw [← e.map_ribbon, map_one])⟩⟩

end NotTwistEquivalent

namespace KleinTwistModel

open MonoidAlgebra

attribute [local instance] kleinStarRing kleinStarModule

/-- The isomorphism of a twist equivalence commutes with `*`. On the Klein group algebra, where
`a* = b`, no twist equivalence of `(1 ⊗ 1, 1)` with itself has `ι(a) = a` and `ι(b) = a b`,
whatever its twist: `ι(a) = a` gives `ι(b) = ι(a*) = ι(a)* = b`.
Catalogue: qt-def-drinfeld-twist-equivalence. -/
theorem starTwistEquiv_klein_apply_ne
    (e : StarTwistEquiv (1 : KleinAlg ⊗[ℂ] KleinAlg) 1 (1 : KleinAlg ⊗[ℂ] KleinAlg) 1) :
    ¬ (e.toAlgEquiv a = a ∧ e.toAlgEquiv b = a * b) := by
  rintro ⟨ha, hb⟩
  rw [← star_a, e.map_star, ha, star_a] at hb
  have h := congrArg (coeffAt gb) hb
  simp +decide [coeffAt, single_mul_single] at h

end KleinTwistModel
