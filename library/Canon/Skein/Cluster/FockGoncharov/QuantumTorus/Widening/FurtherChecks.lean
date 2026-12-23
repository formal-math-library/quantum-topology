import Canon.Skein.Cluster.FockGoncharov.QuantumTorus


noncomputable section

namespace FockGoncharovQuantumTorusFurtherChecks

open LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus

theorem zpow_mul_zpow_of_mul {G : Type*} [Group G] {C u v : G} (hC : ∀ x, Commute C x)
    (h : v * u = C * u * v) (m n : ℤ) : v ^ n * u ^ m = C ^ (m * n) * u ^ m * v ^ n := by
  have h1 : SemiconjBy v u (C * u) := h
  have h2 : v * u ^ m = C ^ m * u ^ m * v := by
    have := h1.zpow_right m
    rwa [SemiconjBy, (hC u).mul_zpow] at this
  have h3 : SemiconjBy (u ^ m) v (C ^ (-m) * v) := by
    show u ^ m * v = C ^ (-m) * v * u ^ m
    rw [mul_assoc, h2, ← mul_assoc, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have h4 : u ^ m * v ^ n = C ^ (-m * n) * v ^ n * u ^ m := by
    have := h3.zpow_right n
    rwa [SemiconjBy, ((hC v).zpow_left (-m)).mul_zpow, ← zpow_mul] at this
  rw [mul_assoc, h4, ← mul_assoc, ← mul_assoc, ← zpow_add,
    show m * n + -m * n = 0 by ring, zpow_zero, one_mul]

theorem zpow_mul_zpow_of_mul' {G : Type*} [Group G] {C u v : G} (hC : ∀ x, Commute C x)
    (h : v * u = C * u * v) (m n : ℤ) : u ^ m * v ^ n = C ^ (-(m * n)) * v ^ n * u ^ m := by
  rw [mul_assoc, zpow_mul_zpow_of_mul hC h, ← mul_assoc, ← mul_assoc, ← zpow_add,
    neg_add_cancel, zpow_zero, one_mul]

theorem triangleForm_apply' (k n : Fin 3 → ℤ) :
    triangleForm k n = -(k 0 * n 1 + k 1 * n 2 + k 2 * n 0) := by
  simp [triangleForm, Fin.sum_univ_three]

variable (R : Type*) [CommRing R]

inductive TrianglePresentationRel (q : Rˣ) :
    FreeAlgebra R (Fin 3 × Bool) → FreeAlgebra R (Fin 3 × Bool) → Prop
  | mul_inv (i : Fin 3) : TrianglePresentationRel q (.ι R (i, true) * .ι R (i, false)) 1
  | inv_mul (i : Fin 3) : TrianglePresentationRel q (.ι R (i, false) * .ι R (i, true)) 1
  | comm (i : Fin 3) : TrianglePresentationRel q
      (algebraMap R _ ↑q * (.ι R (i, true) * .ι R (i + 1, true)))
      (.ι R (i + 1, true) * .ι R (i, true))

abbrev TrianglePresented (q : Rˣ) : Type _ := RingQuot (TrianglePresentationRel R q)

namespace TrianglePresented

variable {R} (q : Rˣ)

def gen (p : Fin 3 × Bool) : TrianglePresented R q := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R p)

theorem gen_mul_inv (i : Fin 3) : gen q (i, true) * gen q (i, false) = 1 := by
  rw [gen, gen, ← map_mul]
  exact (RingQuot.mkAlgHom_rel R (TrianglePresentationRel.mul_inv i)).trans (map_one _)

theorem gen_inv_mul (i : Fin 3) : gen q (i, false) * gen q (i, true) = 1 := by
  rw [gen, gen, ← map_mul]
  exact (RingQuot.mkAlgHom_rel R (TrianglePresentationRel.inv_mul i)).trans (map_one _)

theorem gen_comm (i : Fin 3) : algebraMap R _ ↑q * (gen q (i, true) * gen q (i + 1, true)) =
    gen q (i + 1, true) * gen q (i, true) := by
  simp only [gen, ← map_mul]
  rw [← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (TrianglePresentationRel.comm i)

def genUnit (i : Fin 3) : (TrianglePresented R q)ˣ :=
  ⟨gen q (i, true), gen q (i, false), gen_mul_inv q i, gen_inv_mul q i⟩

def qUnit : (TrianglePresented R q)ˣ :=
  Units.map (algebraMap R (TrianglePresented R q)).toMonoidHom q

theorem qUnit_commute (x : (TrianglePresented R q)ˣ) : Commute (qUnit q) x :=
  Units.ext (by
    rw [Units.val_mul, Units.val_mul]
    exact Algebra.commutes (↑q : R) (x : TrianglePresented R q))

theorem qUnit_zpow (k : ℤ) : ((qUnit q ^ k : (TrianglePresented R q)ˣ) : TrianglePresented R q) =
    algebraMap R _ ↑(q ^ k) := by
  rw [qUnit, ← map_zpow]; rfl

theorem genUnit_comm (i : Fin 3) :
    genUnit q (i + 1) * genUnit q i = qUnit q * genUnit q i * genUnit q (i + 1) :=
  Units.ext ((gen_comm q i).symm.trans (mul_assoc _ _ _).symm)

def wordUnit (a : Fin 3 → ℤ) : (TrianglePresented R q)ˣ :=
  qUnit q ^ (a 0 * a 1 + a 1 * a 2) * genUnit q 0 ^ a 0 * genUnit q 1 ^ a 1 * genUnit q 2 ^ a 2

theorem wordUnit_zero : wordUnit q 0 = 1 := by
  simp [wordUnit]

theorem wordUnit_mul (a b : Fin 3 → ℤ) :
    wordUnit q a * wordUnit q b = qUnit q ^ triangleForm a b * wordUnit q (a + b) := by
  have hC := qUnit_commute q
  have mv : ∀ (k : ℤ) (r s : (TrianglePresented R q)ˣ), r * (qUnit q ^ k * s) =
      qUnit q ^ k * (r * s) := fun k r s => ((hC r).zpow_left k).symm.left_comm s
  have c01 := zpow_mul_zpow_of_mul hC (genUnit_comm q 0)
  have c12 := zpow_mul_zpow_of_mul hC (genUnit_comm q 1)
  have c20 := zpow_mul_zpow_of_mul' hC (genUnit_comm q 2)
  simp only [Fin.isValue, Fin.reduceAdd] at c01 c12 c20
  have s20 : ∀ r, genUnit q 2 ^ a 2 * (genUnit q 0 ^ b 0 * r) =
      qUnit q ^ (-(a 2 * b 0)) * (genUnit q 0 ^ b 0 * (genUnit q 2 ^ a 2 * r)) := fun r => by
    rw [← mul_assoc, c20, mul_assoc, mul_assoc]
  have s10 : ∀ r, genUnit q 1 ^ a 1 * (genUnit q 0 ^ b 0 * r) =
      qUnit q ^ (b 0 * a 1) * (genUnit q 0 ^ b 0 * (genUnit q 1 ^ a 1 * r)) := fun r => by
    rw [← mul_assoc, c01, mul_assoc, mul_assoc]
  have s21 : ∀ r, genUnit q 2 ^ a 2 * (genUnit q 1 ^ b 1 * r) =
      qUnit q ^ (b 1 * a 2) * (genUnit q 1 ^ b 1 * (genUnit q 2 ^ a 2 * r)) := fun r => by
    rw [← mul_assoc, c12, mul_assoc, mul_assoc]
  simp only [wordUnit, mul_assoc, Pi.add_apply]
  rw [mv _ (genUnit q 2 ^ a 2), mv _ (genUnit q 1 ^ a 1), mv _ (genUnit q 0 ^ a 0)]
  rw [s20, mv _ (genUnit q 1 ^ a 1), mv _ (genUnit q 0 ^ a 0)]
  rw [s10, mv _ (genUnit q 0 ^ a 0)]
  rw [s21, mv _ (genUnit q 1 ^ a 1), mv _ (genUnit q 0 ^ b 0), mv _ (genUnit q 0 ^ a 0)]
  rw [← zpow_add, ← mul_assoc (genUnit q 1 ^ a 1), ← zpow_add,
    ← mul_assoc (genUnit q 0 ^ a 0), ← zpow_add]
  simp only [← mul_assoc, ← zpow_add]
  refine congrArg (· * _) (congrArg (· * _) (congrArg (· * _) (congrArg (qUnit q ^ ·) ?_)))
  rw [triangleForm_apply']
  ring

def letter : Fin 3 × Bool → Fin 3 → ℤ
  | (i, true) => Pi.single i 1
  | (i, false) => -Pi.single i 1

theorem triangle_monomial_mul (a b : Fin 3 → ℤ) :
    monomial R q triangleForm a * monomial R q triangleForm b =
      algebraMap R _ ↑(q ^ triangleForm a b) * monomial R q triangleForm (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

theorem triangle_monomial_zero : monomial R q triangleForm 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

theorem triangle_monomial_smul_mul (i : Fin 3) (m n : ℤ) :
    monomial R q triangleForm (m • Pi.single i 1) * monomial R q triangleForm (n • Pi.single i 1) =
      monomial R q triangleForm ((m + n) • Pi.single i 1) := by
  have h : triangleForm (m • Pi.single i 1) (n • Pi.single i 1) = 0 := by
    fin_cases i <;> simp [triangleForm_apply']
  rw [triangle_monomial_mul, h, zpow_zero, Units.val_one, map_one, one_mul, add_smul]

def ZUnit (i : Fin 3) : (Triangle R q)ˣ where
  val := monomial R q triangleForm (Pi.single i 1)
  inv := monomial R q triangleForm (-Pi.single i 1)
  val_inv := by
    have := triangle_monomial_smul_mul q i 1 (-1)
    rwa [one_smul, neg_one_smul, add_neg_cancel, zero_smul, triangle_monomial_zero] at this
  inv_val := by
    have := triangle_monomial_smul_mul q i (-1) 1
    rwa [one_smul, neg_one_smul, neg_add_cancel, zero_smul, triangle_monomial_zero] at this

theorem ZUnit_zpow (i : Fin 3) (n : ℤ) :
    ((ZUnit q i ^ n : (Triangle R q)ˣ) : Triangle R q) =
      monomial R q triangleForm (n • Pi.single i 1) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, zero_smul, triangle_monomial_zero]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    have := triangle_monomial_smul_mul q i k 1
    rwa [one_smul] at this
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    have := triangle_monomial_smul_mul q i (-k) (-1)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this

def toTriangle : TrianglePresented R q →ₐ[R] Triangle R q :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun p => monomial R q triangleForm (letter p), by
    rintro x y (i | i | i)
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, letter]
      exact (ZUnit q i).val_inv
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, letter]
      exact (ZUnit q i).inv_val
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, letter]
      rw [triangle_monomial_mul, triangle_monomial_mul, ← mul_assoc, ← map_mul,
        add_comm (Pi.single i 1 : Fin 3 → ℤ)]
      congr 2
      rw [← Units.val_mul, ← zpow_one_add]
      congr 2
      fin_cases i <;> simp [triangleForm_apply']⟩

theorem toTriangle_gen (p : Fin 3 × Bool) :
    toTriangle q (gen q p) = monomial R q triangleForm (letter p) := by
  rw [toTriangle, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem toTriangle_genUnit_zpow (i : Fin 3) (n : ℤ) :
    toTriangle q ((genUnit q i ^ n : (TrianglePresented R q)ˣ) : TrianglePresented R q) =
      monomial R q triangleForm (n • Pi.single i 1) := by
  have h : Units.map (toTriangle q).toMonoidHom (genUnit q i) = ZUnit q i :=
    Units.ext (toTriangle_gen q (i, true))
  calc toTriangle q ((genUnit q i ^ n : (TrianglePresented R q)ˣ) : TrianglePresented R q)
      = ((Units.map (toTriangle q).toMonoidHom (genUnit q i ^ n) : (Triangle R q)ˣ) :
          Triangle R q) := rfl
    _ = _ := by rw [map_zpow, h, ZUnit_zpow]

theorem toTriangle_wordUnit (a : Fin 3 → ℤ) :
    toTriangle q ((wordUnit q a : (TrianglePresented R q)ˣ) : TrianglePresented R q) =
      monomial R q triangleForm a := by
  simp only [wordUnit, Units.val_mul, map_mul, qUnit_zpow, AlgHom.commutes, toTriangle_genUnit_zpow]
  rw [mul_assoc (algebraMap R _ _), triangle_monomial_mul, ← mul_assoc, ← map_mul, mul_assoc,
    triangle_monomial_mul, ← mul_assoc, ← map_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
    ← zpow_add]
  have hv : a 0 • (Pi.single 0 1 : Fin 3 → ℤ) + a 1 • Pi.single 1 1 + a 2 • Pi.single 2 1 = a := by
    funext j; fin_cases j <;> simp
  have he : a 0 * a 1 + a 1 * a 2 + triangleForm (a 0 • Pi.single 0 1) (a 1 • Pi.single 1 1) +
      triangleForm (a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1) (a 2 • Pi.single 2 1) = 0 := by
    simp [triangleForm_apply']
  rw [hv, he, zpow_zero, Units.val_one, map_one, one_mul]

def ofTriangle : Triangle R q →ₐ[R] TrianglePresented R q :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a =>
      ((wordUnit q a : (TrianglePresented R q)ˣ) : TrianglePresented R q), by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
      rw [← Units.val_mul, wordUnit_mul, Units.val_mul, qUnit_zpow]
    · simp only [FreeAlgebra.lift_ι_apply, map_one]
      rw [wordUnit_zero, Units.val_one]⟩

theorem ofTriangle_monomial (a : Fin 3 → ℤ) :
    ofTriangle q (monomial R q triangleForm a) = (wordUnit q a : TrianglePresented R q) := by
  rw [ofTriangle, monomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem ofTriangle_comp_toTriangle :
    (ofTriangle q).comp (toTriangle q) = AlgHom.id R (TrianglePresented R q) := by
  ext ⟨i, _ | _⟩
  · simp only [Function.comp_apply, AlgHom.coe_comp, AlgHom.id_apply]
    rw [← gen, toTriangle_gen, ofTriangle_monomial]
    fin_cases i <;> simp [letter, wordUnit] <;> rfl
  · simp only [Function.comp_apply, AlgHom.coe_comp, AlgHom.id_apply]
    rw [← gen, toTriangle_gen, ofTriangle_monomial]
    fin_cases i <;> simp [letter, wordUnit] <;> rfl

theorem toTriangle_comp_ofTriangle :
    (toTriangle q).comp (ofTriangle q) = AlgHom.id R (Triangle R q) := by
  ext a
  simp only [Function.comp_apply, AlgHom.coe_comp, AlgHom.id_apply]
  rw [← monomial, ofTriangle_monomial, toTriangle_wordUnit]

def triangleEquiv : TrianglePresented R q ≃ₐ[R] Triangle R q :=
  AlgEquiv.ofAlgHom (toTriangle q) (ofTriangle q) (toTriangle_comp_ofTriangle q)
    (ofTriangle_comp_toTriangle q)

theorem triangleEquiv_gen (i : Fin 3) :
    triangleEquiv q (gen q (i, true)) = monomial R q triangleForm (Pi.single i 1) :=
  toTriangle_gen q (i, true)

theorem toTriangle_bijective : Function.Bijective (toTriangle q) :=
  (triangleEquiv q).bijective

def shift : TrianglePresented R q →ₐ[R] TrianglePresented R q :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun p => gen q (p.1 + 1, p.2), by
    rintro x y (i | i | i)
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply]
      exact gen_mul_inv q (i + 1)
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply]
      exact gen_inv_mul q (i + 1)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
      exact gen_comm q (i + 1)⟩

def shiftVec : (Fin 3 → ℤ) →+ (Fin 3 → ℤ) :=
  AddMonoidHom.mk' (fun a j => a (j - 1)) fun _ _ => rfl

theorem triangleForm_shiftVec (a b : Fin 3 → ℤ) :
    triangleForm (shiftVec a) (shiftVec b) = triangleForm a b := by
  rw [triangleForm_apply', triangleForm_apply']
  simp only [shiftVec, AddMonoidHom.mk'_apply, Fin.isValue, Fin.reduceSub]
  ring

def shiftTriangle : Triangle R q →ₐ[R] Triangle R q :=
  map shiftVec fun a b => by rw [triangleForm_shiftVec]

theorem shift_gen (p : Fin 3 × Bool) : shift q (gen q p) = gen q (p.1 + 1, p.2) := by
  simp only [shift, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem shiftTriangle_monomial (a : Fin 3 → ℤ) :
    shiftTriangle q (monomial R q triangleForm a) = monomial R q triangleForm (shiftVec a) := by
  simp only [shiftTriangle, map, monomial, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

theorem toTriangle_comp_shift :
    (toTriangle q).comp (shift q) = (shiftTriangle q).comp (toTriangle q) := by
  ext ⟨i, _ | _⟩ <;>
  · simp only [Function.comp_apply, AlgHom.coe_comp]
    rw [← gen, shift_gen, toTriangle_gen, toTriangle_gen, shiftTriangle_monomial]
    congr 1
    funext j
    fin_cases i <;> fin_cases j <;> rfl

theorem triangleEquiv_shift (x : TrianglePresented R q) :
    triangleEquiv q (shift q x) = shiftTriangle q (triangleEquiv q x) :=
  DFunLike.congr_fun (toTriangle_comp_shift q) x

end TrianglePresented

end FockGoncharovQuantumTorusFurtherChecks
