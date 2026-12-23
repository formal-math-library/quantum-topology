import Canon.RingTheory.HopfAlgebra.BraidedDual.Reflection
import Canon.RingTheory.HopfAlgebra.Nichols.ArithmeticRootSystem
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open TensorProduct Coalgebra WithConv MonoidAlgebra Polynomial

namespace BraidedDualReflectionSanity

open HopfAlgebra

section General
variable {k : Type} [Field k] {H : Type} [Ring H] [HopfAlgebra k H]

/-- The defining formula of `braidedFiniteDualMul`, with `T = R₁₃ R₂₃`. -/
theorem braidedFiniteDualMul_apply (R : (H ⊗[k] H)ˣ) (x y : finiteDual k H) (z : H) :
    (braidedFiniteDualMul R x y).1.ofConv z = LinearMap.mul' k k (TensorProduct.map x.1.ofConv
      y.1.ofConv (homTensorHomMap (RingHom.id k) H H H H (TensorProduct.map
        (sandwich ∘ₗ TensorProduct.map (antipode k) LinearMap.id)
        (sandwich ∘ₗ TensorProduct.map (antipode k) LinearMap.id)
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k))
            (Algebra.TensorProduct.includeLeft (S := k)) (R : H ⊗[k] H) *
          Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
            (Algebra.TensorProduct.includeLeft (S := k)) (R : H ⊗[k] H))) (comul z))) :=
  rfl

/-- At `R = 1` the braided product of `H̃` is the convolution product of `H°` (the braided dual of
a trivially braided `H` is the ordinary restricted dual). -/
theorem braidedFiniteDualMul_one (x y : finiteDual k H) :
    braidedFiniteDualMul (1 : (H ⊗[k] H)ˣ) x y = x * y := by
  have hc : (sandwich ∘ₗ TensorProduct.map (antipode k) LinearMap.id) (1 : H ⊗[k] H) =
      LinearMap.id := by
    ext z; simp [sandwich, Algebra.TensorProduct.one_def]
  have hT : homTensorHomMap (RingHom.id k) H H H H (TensorProduct.map
      (sandwich ∘ₗ TensorProduct.map (antipode k) LinearMap.id)
      (sandwich ∘ₗ TensorProduct.map (antipode k) LinearMap.id)
        (1 : (H ⊗[k] H) ⊗[k] (H ⊗[k] H))) = LinearMap.id := by
    rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul, homTensorHomMap_apply, hc,
      TensorProduct.map_id]
  apply Subtype.ext
  apply ofConv_injective
  ext z
  rw [braidedFiniteDualMul_apply, Units.val_one, map_one, map_one, mul_one, hT]
  rfl

/-- At `R = 1 ⊗ 1` the Rosso map is `f ↦ f(1) · 1` (the monodromy `R₂₁ R` is trivial). -/
theorem rossoHom_one_tmul_one (x : finiteDual k H) :
    rossoHom ((1 : H) ⊗ₜ[k] (1 : H)) x = x.1.ofConv 1 • (1 : H) := by
  simp [rossoHom, secondLegs, firstLegs, Algebra.TensorProduct.tmul_mul_tmul]

/-- `(ε ⊗ id) : H ⊗ H → H` as an algebra map. -/
abbrev counitLeft : H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H))

/-- `(id ⊗ ε) : H ⊗ H → H` as an algebra map. -/
abbrev counitRight : H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H))

/-- `(ε ⊗ id)(a ⊗ b) = ε(a) b`. -/
theorem counitLeft_tmul (a b : H) : counitLeft (a ⊗ₜ[k] b) = counit (R := k) a • b := by
  simp [counitLeft]

/-- `(id ⊗ ε)(a ⊗ b) = ε(b) a`. -/
theorem counitRight_tmul (a b : H) : counitRight (a ⊗ₜ[k] b) = counit (R := k) b • a := by
  simp [counitRight]

/-- `(ε ⊗ id) ∘ Δ = id`. -/
theorem counitLeft_comul (a : H) : counitLeft (comul (R := k) a) = a := by
  have h : (counitLeft (k := k) (H := H)).toLinearMap =
      (TensorProduct.lid k H).toLinearMap ∘ₗ counit.rTensor H := by
    ext a b; simp
  rw [← AlgHom.toLinearMap_apply, h, LinearMap.comp_apply, rTensor_counit_comul]
  simp

/-- `(id ⊗ ε) ∘ Δ = id`. -/
theorem counitRight_comul (a : H) : counitRight (comul (R := k) a) = a := by
  have h : (counitRight (k := k) (H := H)).toLinearMap =
      (TensorProduct.rid k H).toLinearMap ∘ₗ counit.lTensor H := by
    ext a b; simp
  rw [← AlgHom.toLinearMap_apply, h, LinearMap.comp_apply, lTensor_counit_comul]
  simp

/-- `(ε ⊗ id)(R) = 1` for a quasitriangular `R`. -/
theorem counitLeft_eq_one {R : H ⊗[k] H} (hR : IsQuasitriangular R) : counitLeft R = 1 := by
  let E : (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] H :=
    Algebra.TensorProduct.map counitLeft (AlgHom.id k H)
  have h1 (t : H ⊗[k] H) :
      E (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) t) = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [E, counitLeft_comul]
    | add s t hs ht => simp only [map_add, hs, ht]
  have h2 (t : H ⊗[k] H) : E (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k))
      (AlgHom.id k H) t) = Algebra.TensorProduct.includeRight (counitLeft t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [E, counitLeft_tmul, TensorProduct.smul_tmul]
    | add s t hs ht => simp only [map_add, hs, ht]
  have h3 (t : H ⊗[k] H) : E (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
      (AlgHom.id k H) t) = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [E, counitLeft_tmul]
    | add s t hs ht => simp only [map_add, hs, ht]
  have key := congrArg E hR.comul_left
  rw [map_mul, h1, h2, h3] at key
  have hu : Algebra.TensorProduct.includeRight (counitLeft R) = (1 : H ⊗[k] H) :=
    (IsUnit.mul_eq_right hR.isUnit).1 key.symm
  have := congrArg counitLeft hu
  rwa [Algebra.TensorProduct.includeRight_apply, counitLeft_tmul, Bialgebra.counit_one, one_smul,
    map_one] at this

/-- `(id ⊗ ε)(R) = 1` for a quasitriangular `R`. -/
theorem counitRight_eq_one {R : H ⊗[k] H} (hR : IsQuasitriangular R) : counitRight R = 1 := by
  let E : (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] H :=
    (Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) (Bialgebra.counitAlgHom k H))
  have h0 (a : H) (s : H ⊗[k] H) :
      E ((Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := H) (C := H)
        (D := H)).symm (a ⊗ₜ s)) = a ⊗ₜ counitRight s := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [E, counitRight_tmul, TensorProduct.tmul_smul]
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  have h1 (t : H ⊗[k] H) : E ((Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := H)
      (C := H) (D := H)).symm
        (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) t)) = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply, h0,
        counitRight_comul]
    | add s t hs ht => simp only [map_add, hs, ht]
  have h2 (t : H ⊗[k] H) : E (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k))
      (AlgHom.id k H) t) = (Algebra.TensorProduct.includeLeft (S := k)) (counitRight t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [E, counitRight_tmul, TensorProduct.smul_tmul']
    | add s t hs ht => simp only [map_add, hs, ht]
  have h3 (t : H ⊗[k] H) : E ((Algebra.TensorProduct.includeLeft (S := k)) t) = t := by
    simp [E]
  have key := congrArg E hR.comul_right
  rw [map_mul, h1, h2, h3] at key
  have hu : (Algebra.TensorProduct.includeLeft (S := k)) (counitRight R) = (1 : H ⊗[k] H) :=
    (IsUnit.mul_eq_right hR.isUnit).1 key.symm
  have := congrArg counitRight hu
  rwa [Algebra.TensorProduct.includeLeft_apply, counitRight_tmul, Bialgebra.counit_one, one_smul,
    map_one] at this

/-- Characterisation at a quasitriangular `R`: evaluation at `1` (the counit of the co-end) is
multiplicative for the braided product. -/
theorem braidedFiniteDualMul_apply_one (R : (H ⊗[k] H)ˣ) (hR : IsQuasitriangular (R : H ⊗[k] H))
    (x y : finiteDual k H) :
    (braidedFiniteDualMul R x y).1.ofConv 1 = x.1.ofConv 1 * y.1.ofConv 1 := by
  let act : H ⊗[k] H →ₗ[k] H →ₗ[k] H := sandwich ∘ₗ TensorProduct.map (antipode k) LinearMap.id
  let ev : H ⊗[k] H →ₗ[k] H := LinearMap.applyₗ (1 : H) ∘ₗ act
  have hev (p : H ⊗[k] H) : ev p = LinearMap.mul' k H (TensorProduct.map (antipode k)
      LinearMap.id p) := by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [ev, act, sandwich]
    | add p q hp hq => simp only [map_add, hp, hq]
  have hΦ (t : (H ⊗[k] H) ⊗[k] (H ⊗[k] H)) : homTensorHomMap (RingHom.id k) H H H H
      (TensorProduct.map act act t) (1 ⊗ₜ 1) = TensorProduct.map ev ev t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [ev]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  let j : (H ⊗[k] H) ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] (H ⊗[k] H) :=
    Algebra.TensorProduct.map (AlgHom.id k _) (Algebra.TensorProduct.includeLeft (S := k))
  have hT : Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k))
        (Algebra.TensorProduct.includeLeft (S := k)) (R : H ⊗[k] H) *
      Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
        (Algebra.TensorProduct.includeLeft (S := k)) (R : H ⊗[k] H) =
      j (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) R) := by
    have e13 (t : H ⊗[k] H) : j (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k H) t) =
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k))
            (Algebra.TensorProduct.includeLeft (S := k)) t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [j]
      | add s t hs ht => simp only [map_add, hs, ht]
    have e23 (t : H ⊗[k] H) : j (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
        (AlgHom.id k H) t) = Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
          (Algebra.TensorProduct.includeLeft (S := k)) t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [j]
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [hR.comul_left, map_mul, e13, e23]
  have hj (s : (H ⊗[k] H) ⊗[k] H) :
      TensorProduct.map ev ev (j s) = TensorProduct.map ev (antipode k) s := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p b => simp [j, hev]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hD (t : H ⊗[k] H) : TensorProduct.map ev (antipode k)
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) t) =
        1 ⊗ₜ antipode k (counitLeft t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, hev, AlgHom.id_apply,
        Bialgebra.comulAlgHom_apply, ← LinearMap.rTensor_def, mul_antipode_rTensor_comul_apply,
        counitLeft_tmul, map_smul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul]
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  rw [braidedFiniteDualMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  change LinearMap.mul' k k (TensorProduct.map x.1.ofConv y.1.ofConv
    (homTensorHomMap (RingHom.id k) H H H H (TensorProduct.map act act _) (1 ⊗ₜ 1))) = _
  rw [hΦ, hT, hj, hD, counitLeft_eq_one hR, HopfAlgebra.antipode_one, TensorProduct.map_tmul,
    LinearMap.mul'_apply]

/-- Agreement with the library's braided-dual product `braidedDualMul` (EGNO Ex. 8.25.7(ii),
`qt-def-braided-dual`) on `H°`: at a quasitriangular `R`, `(Δ ⊗ id)(R) = R₁₃ R₂₃` turns
`∑ x(S(aᵢ) z₍₁₎ aⱼ) y(S(bᵢ bⱼ) z₍₂₎)` into `∑ x(S(R¹₍₁₎) z₍₁₎ R¹₍₂₎) y(S(R²) z₍₂₎)`. -/
theorem braidedFiniteDualMul_eq_braidedDualMul (R : (H ⊗[k] H)ˣ)
    (hR : IsQuasitriangular (R : H ⊗[k] H)) (x y : finiteDual k H) :
    (braidedFiniteDualMul R x y).1.ofConv =
      braidedDualMul (R : H ⊗[k] H) x.1.ofConv y.1.ofConv := by
  let act : H ⊗[k] H →ₗ[k] H →ₗ[k] H := sandwich ∘ₗ TensorProduct.map (antipode k) LinearMap.id
  let j : (H ⊗[k] H) ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] (H ⊗[k] H) :=
    Algebra.TensorProduct.map (AlgHom.id k _) (Algebra.TensorProduct.includeLeft (S := k))
  have hT : Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k))
        (Algebra.TensorProduct.includeLeft (S := k)) (R : H ⊗[k] H) *
      Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
        (Algebra.TensorProduct.includeLeft (S := k)) (R : H ⊗[k] H) =
      j (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) R) := by
    have e13 (t : H ⊗[k] H) : j (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k H) t) =
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k))
            (Algebra.TensorProduct.includeLeft (S := k)) t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [j]
      | add s t hs ht => simp only [map_add, hs, ht]
    have e23 (t : H ⊗[k] H) : j (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
        (AlgHom.id k H) t) = Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
          (Algebra.TensorProduct.includeLeft (S := k)) t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [j]
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [hR.comul_left, map_mul, e13, e23]
  ext z
  rw [braidedFiniteDualMul_apply, hT]
  simp only [braidedDualMul]
  clear hT
  generalize (R : H ⊗[k] H) = r
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, LinearMap.add_comp,
      LinearMap.compr₂_apply, LinearMap.lcomp_apply, LinearMap.comp_apply] at hs ht ⊢
    rw [hs, ht]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.id_apply,
      LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.compr₂_apply, LinearMap.lcomp_apply,
      TensorProduct.mapBilinear_apply, LinearMap.llcomp_apply]
    generalize comul (R := k) z = w
    generalize comul (R := k) a = p
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p p' hp hp' =>
      simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply] at hp hp' ⊢
      rw [hp, hp']
    | tmul a₁ a₂ =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' hw hw' => simp only [map_add, hw, hw']
      | tmul u v =>
        simp [j, sandwich, mul_assoc]

/-- `(ε ⊗ id)` on `H ⊗ H` is `secondLegs · ε`. -/
theorem secondLegs_counit (t : H ⊗[k] H) : secondLegs t counit = counitLeft t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [secondLegs, firstLegs, counitLeft_tmul]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- At a quasitriangular `R` the Rosso map sends the unit `ε` of `H̃` to `1`. -/
theorem rossoHom_one (R : H ⊗[k] H) (hR : IsQuasitriangular R) :
    rossoHom R (1 : finiteDual k H) = 1 := by
  have hc (t : H ⊗[k] H) : counitLeft (TensorProduct.comm k H H t) = counitRight t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [counitLeft_tmul, counitRight_tmul]
    | add s t hs ht => simp only [map_add, hs, ht]
  change secondLegs (TensorProduct.comm k H H R * R) counit = 1
  rw [secondLegs_counit, map_mul, hc, counitLeft_eq_one hR, counitRight_eq_one hR, mul_one]

/-- At a triangular `R` (`R₂₁ R = 1`) the Rosso map is `f ↦ f(1) · 1`, and it is multiplicative
for the braided product. -/
theorem rossoHom_mul_of_triangular (R : (H ⊗[k] H)ˣ) (hR : IsQuasitriangular (R : H ⊗[k] H))
    (hT : TensorProduct.comm k H H (R : H ⊗[k] H) * (R : H ⊗[k] H) = 1) (x y : finiteDual k H) :
    rossoHom (R : H ⊗[k] H) (braidedFiniteDualMul R x y) =
      rossoHom (R : H ⊗[k] H) x * rossoHom (R : H ⊗[k] H) y := by
  have h (f : finiteDual k H) : rossoHom (R : H ⊗[k] H) f = f.1.ofConv 1 • (1 : H) := by
    change secondLegs (TensorProduct.comm k H H (R : H ⊗[k] H) * (R : H ⊗[k] H)) f.1.ofConv = _
    rw [hT, Algebra.TensorProduct.one_def]
    simp [secondLegs, firstLegs]
  rw [h, h, h, braidedFiniteDualMul_apply_one R hR, smul_mul_smul_comm, mul_one]

/-- The Rosso map is the Drinfeld–Reshetikhin map of `R₂₁` restricted to `H°`:
`(f ⊗ id)(R₂₁ R) = (id ⊗ f)(R R₂₁)`. -/
theorem rossoHom_eq_drinfeldReshetikhinMap (R : H ⊗[k] H) (x : finiteDual k H) :
    rossoHom R x = drinfeldReshetikhinMap (TensorProduct.comm k H H R) x.1.ofConv := by
  change secondLegs (TensorProduct.comm k H H R * R) x.1.ofConv =
    firstLegs (TensorProduct.comm k H H (TensorProduct.comm k H H R) *
      TensorProduct.comm k H H R) x.1.ofConv
  have hm : TensorProduct.comm k H H (TensorProduct.comm k H H R * R) =
      TensorProduct.comm k H H (TensorProduct.comm k H H R) * TensorProduct.comm k H H R :=
    map_mul (Algebra.TensorProduct.comm k H H) _ _
  rw [secondLegs, LinearMap.comp_apply, LinearEquiv.coe_coe, hm]

end General

section Group
variable {k : Type} [Field k] {G : Type} [Group G]

/-- The invertible element `a ⊗ b` of `k[G] ⊗ k[G]`. -/
def groupR (a b : G) : (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G)ˣ where
  val := single a 1 ⊗ₜ single b 1
  inv := single a⁻¹ 1 ⊗ₜ single b⁻¹ 1
  val_inv := by simp [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
  inv_val := by simp [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]

/-- For `R = a ⊗ b`: `R₁₃ R₂₃ = (a ⊗ a) ⊗ (bb ⊗ 1)`, so `(x · y)(h) = x(a⁻¹ h a) y((bb)⁻¹ h)` on
`H̃ ⊆ k[G]*` (the printed-leg product `R₁₃ R₁₄` gives `x((aa)⁻¹ h) y(b⁻¹ h b)` instead). -/
theorem braidedFiniteDualMul_groupR (a b h : G) (x y : finiteDual k (MonoidAlgebra k G)) :
    (braidedFiniteDualMul (groupR a b) x y).1.ofConv (single h 1) =
      x.1.ofConv (single (a⁻¹ * h * a) 1) * y.1.ofConv (single ((b * b)⁻¹ * h) 1) := by
  simp [braidedFiniteDualMul, groupR, sandwich, CommSemiring.antipode_eq_id, mul_assoc]

/-- For `R = a ⊗ b`: `R₂₁ R = ba ⊗ ab`, so the Rosso map `(f ⊗ id)(R₂₁ R)` is `f ↦ f(ba) · ab`
(distinguishes the leg from `(id ⊗ f)(R₂₁ R) = f(ab) · ba`, and `R₂₁ R` from `R R₂₁`, when `G` is
not abelian). -/
theorem rossoHom_single_tmul (a b : G) (x : finiteDual k (MonoidAlgebra k G)) :
    rossoHom (single a (1 : k) ⊗ₜ[k] single b (1 : k)) x =
      x.1.ofConv (single (b * a) 1) • single (a * b) (1 : k) := by
  simp [rossoHom, secondLegs, firstLegs, Algebra.TensorProduct.tmul_mul_tmul, single_mul_single]

end Group

section Small
variable {k : Type} [Field k] {I : Type} {A : Matrix I I ℤ} {d : I → ℕ} {q : kˣ}
  {O : Type} [Ring O] [Algebra k O]

/-- The `u_q`-coaction induces the given `U_q^L`-coaction: `(incl ⊗ id) ∘ δ' = δ`. -/
theorem smallCoaction_lift (δ : O →ₐ[k] QuantumGroup.LusztigAt k A d q ⊗[k] O)
    (hδ : ∀ x, δ x ∈ (Algebra.TensorProduct.map
      (QuantumGroup.LusztigAt.smallQuantumGroup k A d q).val (AlgHom.id k O)).range) (x : O) :
    Algebra.TensorProduct.map (QuantumGroup.LusztigAt.smallQuantumGroup k A d q).val
      (AlgHom.id k O) (QuantumGroup.LusztigAt.smallCoaction δ hδ x) = δ x := by
  have hinj : Function.Injective (Algebra.TensorProduct.map
      (QuantumGroup.LusztigAt.smallQuantumGroup k A d q).val (AlgHom.id k O)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := O) _ Subtype.val_injective
  exact congrArg Subtype.val ((AlgEquiv.ofInjective _ hinj).apply_symm_apply ⟨δ x, hδ x⟩)

/-- Where `δ` is trivial (`δ z = 1 ⊗ z`, as on the central `Fr*(O(G))`), so is the
`u_q`-coaction. -/
theorem smallCoaction_of_trivial (δ : O →ₐ[k] QuantumGroup.LusztigAt k A d q ⊗[k] O)
    (hδ : ∀ x, δ x ∈ (Algebra.TensorProduct.map
      (QuantumGroup.LusztigAt.smallQuantumGroup k A d q).val (AlgHom.id k O)).range) (z : O)
    (hz : δ z = 1 ⊗ₜ z) : QuantumGroup.LusztigAt.smallCoaction δ hδ z = 1 ⊗ₜ z := by
  have hinj : Function.Injective (Algebra.TensorProduct.map
      (QuantumGroup.LusztigAt.smallQuantumGroup k A d q).val (AlgHom.id k O)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := O) _ Subtype.val_injective
  refine hinj ?_
  rw [smallCoaction_lift, hz, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

end Small

section Fiber
variable {k : Type} [Field k] {O : Type} [Ring O] [Algebra k O]

/-- Degenerate case `Z = k` (one point): the fiber of `O` is `O` itself, the quotient map is
injective (no relation beyond `c = c`). -/
theorem fiberAt_self_injective :
    Function.Injective
      (RingQuot.mkAlgHom k (Algebra.fiberRel (Algebra.ofId k O) (AlgHom.id k k))) := by
  have w : ∀ ⦃x y⦄, Algebra.fiberRel (Algebra.ofId k O) (AlgHom.id k k) x y →
      AlgHom.id k O x = AlgHom.id k O y := by
    rintro _ _ ⟨z, rfl, rfl⟩
    simp [Algebra.ofId_apply]
  intro a b hab
  have := congrArg (RingQuot.liftAlgHom k ⟨AlgHom.id k O, w⟩) hab
  simpa [RingQuot.liftAlgHom_mkAlgHom_apply] using this

/-- The fiber of the affine line `k[X]` over the point `a` is a point,
`k[X] ⊗_{k[X]} k ≅ k`. -/
theorem fiberAt_affineLine (a : k) :
    Nonempty (Algebra.FiberAt (AlgHom.id k k[X]) (Polynomial.aeval a) ≃ₐ[k] k) := by
  have w : ∀ ⦃x y⦄, Algebra.fiberRel (AlgHom.id k k[X]) (Polynomial.aeval a) x y →
      Polynomial.aeval a x = Polynomial.aeval a y := by
    rintro _ _ ⟨p, rfl, rfl⟩
    simp
  have h := RingQuot.mkAlgHom_rel k
    (show Algebra.fiberRel (AlgHom.id k k[X]) (Polynomial.aeval a) X _ from ⟨X, rfl, rfl⟩)
  simp only [aeval_X, AlgHom.commutes] at h
  refine ⟨AlgEquiv.ofAlgHom (RingQuot.liftAlgHom k ⟨Polynomial.aeval a, w⟩) (Algebra.ofId k _)
    (AlgHom.ext fun c => by simp) (RingQuot.ringQuot_ext' k _ _ (Polynomial.algHom_ext ?_))⟩
  simp [h]

/-- Agreement with the source's tensor product: for central `ι`, the fiber is Mathlib's
`k ⊗[Z] O` (`Z` acting on `O` through `ι` and on `k` through `χ`), by `[o] ↦ 1 ⊗ₜ o`; the
inverse is `c ⊗ₜ o ↦ c · [o]`. -/
theorem fiberAt_ringEquiv_tensorProduct {Z : Type} [CommRing Z] [Algebra k Z] (ι : Z →ₐ[k] O)
    (hι : ∀ z x, ι z * x = x * ι z) (χ : Z →ₐ[k] k) :
    letI : Algebra Z O := ι.toRingHom.toAlgebra' hι
    letI : Algebra Z k := χ.toRingHom.toAlgebra
    ∃ e : Algebra.FiberAt ι χ ≃+* k ⊗[Z] O,
      ∀ o, e (RingQuot.mkAlgHom k (Algebra.fiberRel ι χ) o) = 1 ⊗ₜ o := by
  let : Algebra Z O := ι.toRingHom.toAlgebra' hι
  let : Algebra Z k := χ.toRingHom.toAlgebra
  have hk (c : k) : (1 : k) ⊗ₜ[Z] algebraMap k O c = c ⊗ₜ[Z] (1 : O) := by
    have h1 : algebraMap k O c = algebraMap k Z c • (1 : O) := by
      rw [Algebra.smul_def, mul_one]
      exact (ι.commutes c).symm
    rw [h1, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    change χ (algebraMap k Z c) ⊗ₜ[Z] (1 : O) = _
    rw [χ.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have w : ∀ ⦃a b⦄, Algebra.fiberRel ι χ a b →
      Algebra.TensorProduct.includeRight (R := Z) (A := k) a =
        Algebra.TensorProduct.includeRight b := by
    rintro _ _ ⟨z, rfl, rfl⟩
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply, hk]
    change (1 : k) ⊗ₜ[Z] (algebraMap Z O z) = _
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  let φ : Algebra.FiberAt ι χ →ₐ[Z] k ⊗[Z] O :=
    RingQuot.liftAlgHom Z ⟨Algebra.TensorProduct.includeRight, w⟩
  let mk : O →ₐ[Z] Algebra.FiberAt ι χ := RingQuot.mkAlgHom Z (Algebra.fiberRel ι χ)
  have hmk (o : O) : mk o = RingQuot.mkAlgHom k (Algebra.fiberRel ι χ) o :=
    congrArg (fun g : O →+* Algebra.FiberAt ι χ => g o)
      ((RingQuot.mkAlgHom_coe Z (Algebra.fiberRel ι χ)).trans (RingQuot.mkAlgHom_coe k _).symm)
  let f : k →ₐ[Z] Algebra.FiberAt ι χ :=
    { algebraMap k (Algebra.FiberAt ι χ) with
      commutes' := fun z => by
        change algebraMap k _ (χ z) = _
        rw [← mk.commutes z]
        change _ = mk (ι z)
        rw [hmk, RingQuot.mkAlgHom_rel k (show Algebra.fiberRel ι χ (ι z) _ from ⟨z, rfl, rfl⟩),
          AlgHom.commutes] }
  let ψ : k ⊗[Z] O →ₐ[Z] Algebra.FiberAt ι χ :=
    Algebra.TensorProduct.lift f mk fun c _ => Algebra.commute_algebraMap_left c _
  have hφ (o : O) : φ (mk o) = 1 ⊗ₜ o := by
    simp only [φ, mk, RingQuot.liftAlgHom_mkAlgHom_apply,
      Algebra.TensorProduct.includeRight_apply]
  refine ⟨(AlgEquiv.ofAlgHom φ ψ ?_ ?_).toRingEquiv, fun o => by rw [← hmk]; exact hφ o⟩
  · apply Algebra.TensorProduct.ext'
    intro c o
    change φ (f c * mk o) = c ⊗ₜ o
    rw [map_mul, hφ]
    change φ (algebraMap k _ c) * _ = _
    rw [← AlgHom.commutes (RingQuot.mkAlgHom k (Algebra.fiberRel ι χ)) c, ← hmk, hφ, hk,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · apply RingQuot.ringQuot_ext' Z
    ext o
    change ψ (φ (mk o)) = mk o
    rw [hφ, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- The descended coaction on `O ⊗_Z k` is `c` followed by the quotient map. -/
theorem fiberAt_coaction_mk {Z : Type} [CommRing Z] [Algebra k Z] {ι : Z →ₐ[k] O}
    {χ : Z →ₐ[k] k} {B : Type} [Ring B] [Algebra k B] (c : O →ₐ[k] B ⊗[k] O)
    (hc : ∀ z, c (ι z) = 1 ⊗ₜ ι z) (x : O) :
    Algebra.FiberAt.coaction (χ := χ) c hc (RingQuot.mkAlgHom k (Algebra.fiberRel ι χ) x) =
      Algebra.TensorProduct.map (AlgHom.id k B) (RingQuot.mkAlgHom k _) (c x) := by
  rw [Algebra.FiberAt.coaction, RingQuot.liftAlgHom_mkAlgHom_apply]
  rfl

/-- The descent of the trivial coaction `x ↦ 1 ⊗ x` is the trivial coaction of the fiber. -/
theorem fiberAt_coaction_includeRight {Z : Type} [CommRing Z] [Algebra k Z] {ι : Z →ₐ[k] O}
    {χ : Z →ₐ[k] k} {B : Type} [Ring B] [Algebra k B] (y : Algebra.FiberAt ι χ) :
    Algebra.FiberAt.coaction (B := B) Algebra.TensorProduct.includeRight
      (fun _ => Algebra.TensorProduct.includeRight_apply _) y =
      1 ⊗ₜ y := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ y
  rw [fiberAt_coaction_mk]
  simp

end Fiber

section ReflectionEquationAlgebra
variable {k : Type} [Field k] {H : Type} [Ring H] [HopfAlgebra k H]

/-- Agreement of the generators `HopfAlgebra.FDRep.reflectionEquationMatrix` with the source's
`O_K(G)` as a vector space (GJS §3.3.1): the braided dual `H°` (the underlying space of `H̃`) is
exactly the span of the entries `(a_V)ᵢⱼ : h ↦ vⁱ(h vⱼ)` of the finite-dimensional `H`-modules
`V`, over all bases. The source's refinement to irreducible `V` is Peter–Weyl and needs `Rep` to be
semisimple, which a general `H` does not give.
Catalogue: qt-def-reflection-equation-algebra-3. -/
theorem reflectionEquationMatrix_span_eq_finiteDual :
    Submodule.span k {f : WithConv (Module.Dual k H) | ∃ (X : FDRep k H) (n : ℕ)
      (b : Module.Basis (Fin n) k X) (i j : Fin n),
        toConv (X.reflectionEquationMatrix b i j) = f} =
      Subalgebra.toSubmodule (finiteDual k H) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨X, n, b, i, j, rfl⟩
    refine ⟨X, b j, b.coord i, congrArg toConv (LinearMap.ext fun u => ?_)⟩
    simp [FDRep.reflectionEquationMatrix, FDRep.matrixCoefficient]
  · intro f hf
    rw [Subalgebra.mem_toSubmodule] at hf
    obtain ⟨X, v, φ, rfl⟩ := hf
    let b := Module.finBasis k X
    have hf : φ ∘ₗ LinearMap.applyₗ v ∘ₗ X.ρ.toLinearMap =
        ∑ i, ∑ j, (φ (b i) * b.repr v j) • X.reflectionEquationMatrix b i j := by
      ext u
      have hv : φ (X.ρ u v) = ∑ i, ∑ j, φ (b i) * (b.repr v j * b.coord i (X.ρ u (b j))) := by
        conv_lhs => rw [← b.sum_repr v, ← b.sum_dual_apply_smul_coord φ]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [FDRep.reflectionEquationMatrix, FDRep.matrixCoefficient, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.applyₗ_apply_apply, AlgHom.coe_toLinearMap, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, hv]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hf]
    simp only [toConv_sum, toConv_smul]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨X, _, b, i, j, rfl⟩)

end ReflectionEquationAlgebra

end BraidedDualReflectionSanity
