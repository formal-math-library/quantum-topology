import Canon.RepresentationTheory.QuantumGroup.CqTensor

noncomputable section
open TensorProduct QuantumGroup

namespace QT.Witnesses.RepresentationTheory.QuantumGroup.CqTensor

variable {K : Type*} [CommRing K] (A : Matrix Unit Unit ℤ) (d : Unit → ℕ) (q : Kˣ)

local notation "gen" => UqAt.gen (k := K) A d q

theorem rel_K_Kinv (i : Unit) : gen (.K i) * gen (.Kinv i) = 1 := by
  rw [UqAt.gen, UqAt.gen, ← map_mul, RingQuot.mkAlgHom_rel K (UqAt.Rel.K_Kinv i), map_one]

theorem rel_Kinv_K (i : Unit) : gen (.Kinv i) * gen (.K i) = 1 := by
  rw [UqAt.gen, UqAt.gen, ← map_mul, RingQuot.mkAlgHom_rel K (UqAt.Rel.Kinv_K i), map_one]

theorem rel_K_E (i j : Unit) :
    gen (.K i) * gen (.E j) = (((q ^ d i) ^ A i j : Kˣ) : K) • (gen (.E j) * gen (.K i)) := by
  rw [UqAt.gen, UqAt.gen, ← map_mul, RingQuot.mkAlgHom_rel K (UqAt.Rel.K_E i j), map_smul,
    map_mul]

theorem rel_K_F (i j : Unit) :
    gen (.K i) * gen (.F j) = (((q ^ d i) ^ (-A i j) : Kˣ) : K) • (gen (.F j) * gen (.K i)) := by
  rw [UqAt.gen, UqAt.gen, ← map_mul, RingQuot.mkAlgHom_rel K (UqAt.Rel.K_F i j), map_smul,
    map_mul]

theorem rel_E_F (i : Unit) : (((q ^ d i : Kˣ) - ((q ^ d i)⁻¹ : Kˣ) : K)) •
    (gen (.E i) * gen (.F i) - gen (.F i) * gen (.E i)) = gen (.K i) - gen (.Kinv i) := by
  rw [UqAt.gen, UqAt.gen, UqAt.gen, UqAt.gen, ← map_mul, ← map_mul, ← map_sub, ← map_smul,
    RingQuot.mkAlgHom_rel K (UqAt.Rel.E_F i), map_sub]

/-- `E K⁻¹ = c K⁻¹ E` where `K E = c E K`. -/
theorem rel_E_Kinv (i : Unit) :
    gen (.E i) * gen (.Kinv i) = (((q ^ d i) ^ A i i : Kˣ) : K) • (gen (.Kinv i) * gen (.E i)) := by
  calc gen (.E i) * gen (.Kinv i)
      = gen (.Kinv i) * (gen (.K i) * gen (.E i)) * gen (.Kinv i) := by
        rw [← mul_assoc, rel_Kinv_K, one_mul]
    _ = _ := by
        rw [rel_K_E, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, rel_K_Kinv, mul_one]

/-- `K⁻¹ F K = c F` where `K F = c⁻¹ F K`. -/
theorem rel_Kinv_F_K (i : Unit) : gen (.Kinv i) * gen (.F i) * gen (.K i) =
    (((q ^ d i) ^ A i i : Kˣ) : K) • gen (.F i) := by
  have h : gen (.F i) = (((q ^ d i) ^ (-A i i) : Kˣ) : K) •
      (gen (.Kinv i) * gen (.F i) * gen (.K i)) := by
    rw [mul_assoc, ← mul_smul_comm, ← rel_K_F, ← mul_assoc, rel_Kinv_K, one_mul]
  calc gen (.Kinv i) * gen (.F i) * gen (.K i)
      = ((((q ^ d i) ^ A i i : Kˣ) : K) * (((q ^ d i) ^ (-A i i) : Kˣ) : K)) •
          (gen (.Kinv i) * gen (.F i) * gen (.K i)) := by
        rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    _ = _ := by rw [← smul_smul, ← h]

theorem neg_mul' (x y : UqAt A d q) : -x * y = -(x * y) := neg_mul x y

theorem mul_neg' (x y : UqAt A d q) : x * -y = -(x * y) := mul_neg x y

theorem neg_mul_neg' (x y : UqAt A d q) : -x * -y = x * y := neg_mul_neg x y

theorem neg_add_cancel' (x : UqAt A d q) : -x + x = 0 := neg_add_cancel x

theorem add_neg_cancel' (x : UqAt A d q) : x + -x = 0 := add_neg_cancel x

theorem smul_neg' (c : K) (x : UqAt A d q) : c • -x = -(c • x) := smul_neg c x

theorem neg_sub' (x y : UqAt A d q) : -(x - y) = y - x := neg_sub x y

/-- `K` commutes with `E F`. -/
theorem rel_K_EF (i : Unit) :
    gen (.K i) * (gen (.E i) * gen (.F i)) = gen (.E i) * gen (.F i) * gen (.K i) := by
  rw [← mul_assoc, rel_K_E, smul_mul_assoc, mul_assoc, rel_K_F, mul_smul_comm, smul_smul,
    ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul, mul_assoc]

/-- The coproduct of the rank-one presentation:
`Δ E = E ⊗ 1 + K ⊗ E`, `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`, `Δ K^{±1} = K^{±1} ⊗ K^{±1}`. -/
def comulRankOne : UqAt A d q →ₐ[K] UqAt A d q ⊗[K] UqAt A d q :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun
    | .E i => gen (.E i) ⊗ₜ 1 + gen (.K i) ⊗ₜ gen (.E i)
    | .F i => gen (.F i) ⊗ₜ gen (.Kinv i) + 1 ⊗ₜ gen (.F i)
    | .K i => gen (.K i) ⊗ₜ gen (.K i)
    | .Kinv i => gen (.Kinv i) ⊗ₜ gen (.Kinv i), by
    rintro _ _ ⟨⟩
    all_goals first | exact absurd (Subsingleton.elim _ _) ‹_ ≠ _› | skip
    all_goals
      simp only [map_mul, map_one, map_smul, map_sub, FreeAlgebra.lift_ι_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, mul_one, one_mul,
        Algebra.TensorProduct.one_def]
    all_goals
      simp only [PUnit.eq_punit, rel_K_Kinv, rel_Kinv_K, rel_K_E, rel_K_F,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
    rw [rel_E_Kinv, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    calc _ = (((q ^ d () : Kˣ) - ((q ^ d ())⁻¹ : Kˣ) : K)) •
          ((gen (.E ()) * gen (.F ()) - gen (.F ()) * gen (.E ())) ⊗ₜ[K] gen (.Kinv ()) +
            gen (.K ()) ⊗ₜ[K] (gen (.E ()) * gen (.F ()) - gen (.F ()) * gen (.E ()))) := by
          rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; congr 1; abel
      _ = _ := by
          rw [smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, rel_E_F,
            TensorProduct.sub_tmul, TensorProduct.tmul_sub]
          abel⟩

/-- The counit of the rank-one presentation: `E, F ↦ 0`, `K^{±1} ↦ 1`. -/
def counitRankOne : UqAt A d q →ₐ[K] K :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun
    | .E _ => 0 | .F _ => 0 | .K _ => 1 | .Kinv _ => 1, by
    rintro _ _ ⟨⟩
    all_goals first | exact absurd (Subsingleton.elim _ _) ‹_ ≠ _› | skip
    all_goals simp only [map_mul, map_one, map_smul, map_sub, FreeAlgebra.lift_ι_apply, mul_one,
      mul_zero, smul_zero, sub_self]⟩

theorem mk_eq_gen (g : Gen Unit) :
    RingQuot.mkAlgHom K (UqAt.Rel A d q) (FreeAlgebra.ι K g) = gen g := rfl

theorem comulRankOne_E (i : Unit) :
    comulRankOne A d q (gen (.E i)) = gen (.E i) ⊗ₜ 1 + gen (.K i) ⊗ₜ gen (.E i) := by
  rw [UqAt.gen, comulRankOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

theorem comulRankOne_F (i : Unit) :
    comulRankOne A d q (gen (.F i)) = gen (.F i) ⊗ₜ gen (.Kinv i) + 1 ⊗ₜ gen (.F i) := by
  rw [UqAt.gen, comulRankOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

theorem comulRankOne_K (i : Unit) :
    comulRankOne A d q (gen (.K i)) = gen (.K i) ⊗ₜ gen (.K i) := by
  rw [UqAt.gen, comulRankOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

theorem comulRankOne_Kinv (i : Unit) :
    comulRankOne A d q (gen (.Kinv i)) = gen (.Kinv i) ⊗ₜ gen (.Kinv i) := by
  rw [UqAt.gen, comulRankOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

theorem counitRankOne_gen (g : Gen Unit) : counitRankOne A d q (gen g) =
    match g with | .E _ => 0 | .F _ => 0 | .K _ => 1 | .Kinv _ => 1 := by
  rw [UqAt.gen, counitRankOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The rank-one presentation `UqAt A d q` is a bialgebra with the standard coproduct
(coassociativity and the counit laws checked on generators). -/
@[instance_reducible] def bialgebraRankOne : Bialgebra K (UqAt A d q) :=
  Bialgebra.ofAlgHom (comulRankOne A d q) (counitRankOne A d q)
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, mk_eq_gen,
          comulRankOne_E, comulRankOne_F, comulRankOne_K, comulRankOne_Kinv,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Algebra.TensorProduct.assoc_tmul,
          map_add, TensorProduct.add_tmul, map_one, Algebra.TensorProduct.one_def,
          add_assoc, TensorProduct.tmul_add])
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [AlgHom.coe_comp, Function.comp_apply, mk_eq_gen,
          comulRankOne_E, comulRankOne_F, comulRankOne_K, comulRankOne_Kinv, counitRankOne_gen,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.lid_symm_apply, map_add, TensorProduct.zero_tmul,
          map_one, zero_add])
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      cases x <;>
        simp only [AlgHom.coe_comp, Function.comp_apply, mk_eq_gen,
          comulRankOne_E, comulRankOne_F, comulRankOne_K, comulRankOne_Kinv, counitRankOne_gen,
          Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.rid_symm_apply, map_add, TensorProduct.tmul_zero,
          map_one, add_zero])

open MulOpposite in
/-- The antipode as an algebra map to the opposite algebra:
`S E = -K⁻¹ E`, `S F = -F K`, `S K = K⁻¹`, `S K⁻¹ = K`. -/
def antipodeOp : UqAt A d q →ₐ[K] (UqAt A d q)ᵐᵒᵖ :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun
    | .E i => op (-(gen (.Kinv i) * gen (.E i)))
    | .F i => op (-(gen (.F i) * gen (.K i)))
    | .K i => op (gen (.Kinv i))
    | .Kinv i => op (gen (.K i)), by
    rintro _ _ ⟨⟩
    all_goals first | exact absurd (Subsingleton.elim _ _) ‹_ ≠ _› | skip
    all_goals
      apply unop_injective
      simp only [map_mul, map_one, map_smul, map_sub, FreeAlgebra.lift_ι_apply, unop_mul,
        unop_op, unop_one, unop_smul, unop_sub, PUnit.eq_punit, rel_K_Kinv, rel_Kinv_K]
    · rw [neg_mul', mul_neg', mul_assoc, rel_E_Kinv, mul_smul_comm, smul_neg', ← mul_assoc]
    · rw [neg_mul', mul_neg', mul_assoc, rel_K_Kinv, mul_one, ← mul_assoc, rel_Kinv_F_K,
        smul_neg', smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_smul]
    · have h : gen (.Kinv ()) * gen (.E ()) * (gen (.F ()) * gen (.K ())) =
          gen (.E ()) * gen (.F ()) := by
        rw [← mul_assoc, mul_assoc (gen (.Kinv ())), mul_assoc, ← rel_K_EF, ← mul_assoc,
          rel_Kinv_K, one_mul]
      have h' : gen (.F ()) * gen (.K ()) * (gen (.Kinv ()) * gen (.E ())) =
          gen (.F ()) * gen (.E ()) := by
        rw [mul_assoc, ← mul_assoc (gen (.K ())), rel_K_Kinv, one_mul]
      rw [neg_mul_neg', neg_mul_neg', h, h', ← neg_sub', smul_neg', rel_E_F, neg_sub']⟩

/-- The antipode `S`, an anti-multiplicative linear map. -/
def antipodeRankOne : UqAt A d q →ₗ[K] UqAt A d q :=
  (MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ (antipodeOp A d q).toLinearMap

theorem antipodeRankOne_apply (x : UqAt A d q) :
    antipodeRankOne A d q x = MulOpposite.unop (antipodeOp A d q x) := rfl

theorem antipodeRankOne_one : antipodeRankOne A d q 1 = 1 := by
  rw [antipodeRankOne_apply, map_one, MulOpposite.unop_one]

theorem antipodeRankOne_mul (x y : UqAt A d q) :
    antipodeRankOne A d q (x * y) = antipodeRankOne A d q y * antipodeRankOne A d q x := by
  rw [antipodeRankOne_apply, map_mul, MulOpposite.unop_mul]; rfl

theorem antipodeRankOne_gen (g : Gen Unit) : antipodeRankOne A d q (gen g) =
    match g with
    | .E i => -(gen (.Kinv i) * gen (.E i))
    | .F i => -(gen (.F i) * gen (.K i))
    | .K i => gen (.Kinv i)
    | .Kinv i => gen (.K i) := by
  rw [antipodeRankOne_apply, UqAt.gen, antipodeOp, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  cases g <;> rfl

/-- `x ⊗ y ↦ S(x) y`. -/
def convL : UqAt A d q ⊗[K] UqAt A d q →ₗ[K] UqAt A d q :=
  LinearMap.mul' K _ ∘ₗ (antipodeRankOne A d q).rTensor _

/-- `x ⊗ y ↦ x S(y)`. -/
def convR : UqAt A d q ⊗[K] UqAt A d q →ₗ[K] UqAt A d q :=
  LinearMap.mul' K _ ∘ₗ (antipodeRankOne A d q).lTensor _

/-- `c ⊗ d ↦ S(c) z d`. -/
def twistL (z : UqAt A d q) : UqAt A d q ⊗[K] UqAt A d q →ₗ[K] UqAt A d q :=
  LinearMap.mul' K _ ∘ₗ
    TensorProduct.map (LinearMap.mulRight K z ∘ₗ antipodeRankOne A d q) LinearMap.id

/-- `a ⊗ b ↦ a z S(b)`. -/
def twistR (z : UqAt A d q) : UqAt A d q ⊗[K] UqAt A d q →ₗ[K] UqAt A d q :=
  LinearMap.mul' K _ ∘ₗ
    TensorProduct.map (LinearMap.mulRight K z) (antipodeRankOne A d q)

theorem convL_mul (u w : UqAt A d q ⊗[K] UqAt A d q) :
    convL A d q (u * w) = twistL A d q (convL A d q u) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w w' h h' => rw [mul_add, map_add, h, h', map_add]
  | tmul c e =>
    induction u using TensorProduct.induction_on with
    | zero => simp [twistL]
    | add u u' h h' => rw [add_mul, map_add, h, h', map_add, twistL, twistL, twistL]; simp [add_mul,
        mul_add]
    | tmul a b =>
      simp [convL, twistL, antipodeRankOne_mul, mul_assoc]

theorem convR_mul (u w : UqAt A d q ⊗[K] UqAt A d q) :
    convR A d q (u * w) = twistR A d q (convR A d q w) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' h h' => rw [add_mul, map_add, h, h', map_add]
  | tmul a b =>
    induction w using TensorProduct.induction_on with
    | zero => simp [twistR]
    | add w w' h h' => rw [mul_add, map_add, h, h', map_add, twistR, twistR, twistR]; simp [add_mul,
        mul_add]
    | tmul c e =>
      simp [convR, twistR, antipodeRankOne_mul, mul_assoc]

theorem twistL_algebraMap (r : K) (w : UqAt A d q ⊗[K] UqAt A d q) :
    twistL A d q (algebraMap K _ r) w = r • convL A d q w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w w' h h' => rw [map_add, h, h', map_add, smul_add]
  | tmul c e => simp [twistL, convL, Algebra.algebraMap_eq_smul_one]

theorem twistR_algebraMap (r : K) (w : UqAt A d q ⊗[K] UqAt A d q) :
    twistR A d q (algebraMap K _ r) w = r • convR A d q w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w w' h h' => rw [map_add, h, h', map_add, smul_add]
  | tmul c e => simp [twistR, convR, Algebra.algebraMap_eq_smul_one]

theorem convL_comul (x : UqAt A d q) :
    convL A d q (comulRankOne A d q x) = algebraMap K _ (counitRankOne A d q x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K _ x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    simp [convL, Algebra.TensorProduct.one_def, antipodeRankOne_one,
      Algebra.algebraMap_eq_smul_one]
  | grade1 g =>
    rw [mk_eq_gen]
    cases g <;>
      simp [convL, comulRankOne_E, comulRankOne_F, comulRankOne_K, comulRankOne_Kinv,
        counitRankOne_gen, antipodeRankOne_gen, antipodeRankOne_one, rel_K_Kinv, rel_Kinv_K]
    rw [neg_mul', mul_assoc, rel_K_Kinv, mul_one, neg_add_cancel']
  | mul a b ha hb =>
    rw [map_mul, map_mul, convL_mul, ha, twistL_algebraMap, hb, map_mul, map_mul,
      Algebra.smul_def]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add, map_add]

theorem convR_comul (x : UqAt A d q) :
    convR A d q (comulRankOne A d q x) = algebraMap K _ (counitRankOne A d q x) := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K _ x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    simp [convR, Algebra.TensorProduct.one_def, antipodeRankOne_one,
      Algebra.algebraMap_eq_smul_one]
  | grade1 g =>
    rw [mk_eq_gen]
    cases g <;>
      simp [convR, comulRankOne_E, comulRankOne_F, comulRankOne_K, comulRankOne_Kinv,
        counitRankOne_gen, antipodeRankOne_gen, antipodeRankOne_one, rel_K_Kinv, rel_Kinv_K]
    rw [mul_neg', ← mul_assoc, rel_K_Kinv, one_mul, add_neg_cancel']
  | mul a b ha hb =>
    rw [map_mul, map_mul, convR_mul, hb, twistR_algebraMap, ha, map_mul, map_mul,
      Algebra.smul_def]
    exact Algebra.commutes _ _
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add, map_add]

/-- The rank-one presentation `UqAt A d q` is a Hopf algebra with the standard coproduct,
counit and antipode. -/
@[instance_reducible] def hopfAlgebraRankOne : HopfAlgebra K (UqAt A d q) :=
  letI := bialgebraRankOne A d q
  { antipode := antipodeRankOne A d q
    mul_antipode_rTensor_comul := LinearMap.ext fun x => convL_comul A d q x
    mul_antipode_lTensor_comul := LinearMap.ext fun x => convR_comul A d q x }

section Standard

attribute [local instance] hopfAlgebraRankOne

/-- Every rank-one presentation, with the coproduct, counit and antipode above, carries the
standard Hopf structure of `UqAt.IsStandardHopf`. -/
theorem isStandardHopf_rankOne {k : Type*} [Field k] (A : Matrix Unit Unit ℤ) (d : Unit → ℕ)
    (q : kˣ) : UqAt.IsStandardHopf A d q where
  algebra_eq := rfl
  isGroupLikeElem_K i := ⟨counitRankOne_gen A d q (.K i), comulRankOne_K A d q i⟩
  isGroupLikeElem_Kinv i := ⟨counitRankOne_gen A d q (.Kinv i), comulRankOne_Kinv A d q i⟩
  comul_E i := comulRankOne_E A d q i
  comul_F i := comulRankOne_F A d q i
  counit_E i := counitRankOne_gen A d q (.E i)
  counit_F i := counitRankOne_gen A d q (.F i)

/-- `q = 2 ∈ ℚˣ`, not a root of unity. -/
def qTwo : ℚˣ := Units.mk0 2 two_ne_zero

/-- The Drinfeld–Jimbo quantum group `U_q(sl₂)` over `ℚ` at `q = 2` (Cartan matrix `(2)`,
`d = 1`), with `Δ E = E ⊗ 1 + K ⊗ E`, `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`, `K^{±1}` grouplike,
`ε(E) = ε(F) = 0`, `S E = -K⁻¹E`, `S F = -FK`: the standard Hopf structure of EGNO §5.6–5.7. -/
instance isStandardHopf_uqsl2 :
    UqAt.IsStandardHopf (k := ℚ) (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 qTwo :=
  isStandardHopf_rankOne _ _ _

end Standard

end QT.Witnesses.RepresentationTheory.QuantumGroup.CqTensor
