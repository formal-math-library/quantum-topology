import Canon.Published2.BMWPresentation
import Canon.Published2.TemperleyLieb.Crossing.Sanity
import Canon.Lemmas.BMW.Basic
import Canon.Lemmas.Links2.BMW.Presentation
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Tests for the presentation of the Birman–Murakami–Wenzl algebras

Values: the loop value of the official algebra `BMWAlgebraB` for an invertible skein parameter, the
generic loop value, the number of generating symbols, the parameters of the Kauffman bracket.

Properties: two units are the first parameters of exactly one algebra; the generic parameters are
algebraically independent; on one strand the algebra consists of the scalars; the algebra is the
official one, and has the Temperley–Lieb algebra as a quotient.

Non-examples: the integers `1` and `3` are not the first two parameters of an algebra.
-/

namespace Published2.BMWPresentationSanity

open Published2.BMWPresentation TemperleyLiebB

section parameters

variable {R : Type*} [CommRing R]

/-- When the skein parameter is invertible, the loop value is that of the official algebra
`BMWAlgebraB`. -/
theorem loop_eq_delta (P : Parameters R) (z : Rˣ) (h : P.z = z) :
    P.δ = BMWAlgebraB.delta P.a z := by
  have h1 := P.a_add_inv
  have h2 : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := z.mul_inv
  rw [h] at h1
  rw [BMWAlgebraB.delta, h1]
  linear_combination (-(P.δ + 1)) * h2

/-- Two units are the first two parameters of exactly one algebra. -/
theorem existsUnique_parameters (a z : Rˣ) : ∃! P : Parameters R, P.a = a ∧ P.z = z := by
  refine ⟨⟨a, z, BMWAlgebraB.delta a z, ?_⟩, ⟨rfl, rfl⟩, ?_⟩
  · have h2 : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := z.mul_inv
    rw [BMWAlgebraB.delta]
    linear_combination (-((a : R) + ((a⁻¹ : Rˣ) : R))) * h2
  · rintro ⟨a', z', δ, h⟩ ⟨rfl, rfl⟩
    have h1 : δ = BMWAlgebraB.delta a' z := loop_eq_delta ⟨a', z, δ, h⟩ z rfl
    subst h1
    rfl

/-- When the skein parameter is not invertible, the loop value is not determined: modulo `5` every
value is allowed for `a = 2` and `z = 0`. -/
theorem exists_parameters_zero (δ : ZMod 5) :
    ∃ P : Parameters (ZMod 5), (P.a : ZMod 5) = 2 ∧ P.z = 0 ∧ P.δ = δ :=
  ⟨⟨⟨2, 3, by decide, by decide⟩, 0, δ, by revert δ; decide⟩, rfl, rfl, rfl⟩

/-- Over the integers there are no parameters with `a = 1` and `z = 3`, since `2` is not divisible
by `3`. -/
theorem not_exists_parameters : ¬ ∃ P : Parameters ℤ, P.a = 1 ∧ P.z = 3 := by
  rintro ⟨P, ha, hz⟩
  have h := P.a_add_inv
  rw [ha, hz, inv_one, Units.val_one] at h
  omega

end parameters

section generic

variable (K : Type*) [Field K]

/-- The generic parameters `a` and `z` are algebraically independent. -/
theorem algebraicIndependent_generic :
    AlgebraicIndependent K
      ![((Parameters.generic K).a : FractionRing (MvPolynomial (Fin 2) K)),
        (Parameters.generic K).z] := by
  have h := (MvPolynomial.algebraicIndependent_X (Fin 2) K).map'
    (f := IsScalarTower.toAlgHom K _ (FractionRing (MvPolynomial (Fin 2) K)))
    (IsFractionRing.injective _ _)
  convert h using 1
  ext i
  fin_cases i <;> rfl

/-- The generic loop value is `(a + a⁻¹) / z - 1`. -/
theorem generic_loop :
    (Parameters.generic K).δ = ((Parameters.generic K).a +
      ((Parameters.generic K).a : FractionRing (MvPolynomial (Fin 2) K))⁻¹) /
        (Parameters.generic K).z - 1 :=
  rfl

end generic

section generators

/-- There are three generating symbols for each pair of neighbouring strands. -/
theorem card_generator (n : ℕ) : Nat.card (Generator n) = 3 * (n - 1) := by
  let f : Generator n ≃ Fin 3 × Fin (n - 1) :=
    { toFun := fun x => match x with
        | .g i => (0, i)
        | .gInv i => (1, i)
        | .e i => (2, i)
      invFun := fun x => ![.g x.2, .gInv x.2, .e x.2] x.1
      left_inv := by rintro (i | i | i) <;> rfl
      right_inv := by
        rintro ⟨k, i⟩
        fin_cases k <;> rfl }
  rw [Nat.card_congr f, Nat.card_prod, Nat.card_fin, Nat.card_fin]

end generators

section relations

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}

/-- The values of the generating symbols that are given by units `G i` and elements `E i` of an
algebra. -/
def values (G : Fin (n - 1) → Aˣ) (E : Fin (n - 1) → A) : Generator n → A
  | .g i => G i
  | .gInv i => ((G i)⁻¹ : Aˣ)
  | .e i => E i

/-- Values of the generating symbols respect the defining relations when they satisfy them. -/
theorem respects {P : Parameters R} {G : Fin (n - 1) → Aˣ} {E : Fin (n - 1) → A}
    (hbraid : ∀ i j : Fin (n - 1), Nat.dist i j = 1 → (G i : A) * G j * G i = G j * G i * G j)
    (hgg : ∀ i j : Fin (n - 1), 2 ≤ Nat.dist i j → (G i : A) * G j = G j * G i)
    (hge : ∀ i j : Fin (n - 1), 2 ≤ Nat.dist i j → (G i : A) * E j = E j * G i)
    (hee : ∀ i j : Fin (n - 1), 2 ≤ Nat.dist i j → E i * E j = E j * E i)
    (hskein : ∀ i, (G i : A) + ((G i)⁻¹ : Aˣ) = P.z • (1 + E i))
    (heee : ∀ i j : Fin (n - 1), Nat.dist i j = 1 → E i * E j * E i = E i)
    (hgge : ∀ i j : Fin (n - 1), Nat.dist i j = 1 → (G i : A) * G j * E i = E j * E i)
    (hegg : ∀ i j : Fin (n - 1), Nat.dist i j = 1 → E i * (G j : A) * G i = E i * E j)
    (hgE : ∀ i, (G i : A) * E i = ((P.a⁻¹ : Rˣ) : R) • E i)
    (hEg : ∀ i, E i * (G i : A) = ((P.a⁻¹ : Rˣ) : R) • E i)
    (hege : ∀ i j : Fin (n - 1), Nat.dist i j = 1 → E i * (G j : A) * E i = (P.a : R) • E i)
    (hsq : ∀ i, E i * E i = P.δ • E i) (x y : FreeAlgebra R (Generator n)) (h : Rel P n x y) :
    FreeAlgebra.lift R (values G E) x = FreeAlgebra.lift R (values G E) y := by
  have h1 : ∀ i, FreeAlgebra.lift R (values G E) (FreeAlgebra.ι R (.g i)) = G i := fun i =>
    FreeAlgebra.lift_ι_apply _ _
  have h2 : ∀ i, FreeAlgebra.lift R (values G E) (FreeAlgebra.ι R (.gInv i)) = ((G i)⁻¹ : Aˣ) :=
    fun i => FreeAlgebra.lift_ι_apply _ _
  have h3 : ∀ i, FreeAlgebra.lift R (values G E) (FreeAlgebra.ι R (.e i)) = E i := fun i =>
    FreeAlgebra.lift_ι_apply _ _
  cases h <;> simp only [map_mul, map_add, map_smul, map_one, h1, h2, h3, Units.mul_inv,
    Units.inv_mul, hskein, hgE, hEg, hsq]
  case braid i j h => exact hbraid i j h
  case g_comm i j h => exact hgg i j h
  case g_e_comm i j h => exact hge i j h
  case e_comm i j h => exact hee i j h
  case e_e_e i j h => exact heee i j h
  case g_g_e i j h => exact hgge i j h
  case e_g_g i j h => exact hegg i j h
  case e_g_e i j h => exact hege i j h

/-- The homomorphism given by values of the generating symbols has these values. -/
theorem lift_apply (P : Parameters R)
    (f : {f : Generator n → A //
      ∀ x y, Rel P n x y → FreeAlgebra.lift R f x = FreeAlgebra.lift R f y}) (x : Generator n) :
    lift P n f (BMWAlgebra.mk P n (FreeAlgebra.ι R x)) = f.1 x :=
  lift_mk_ι f x

/-- On one strand the algebra consists of the scalars. -/
theorem bijective_algebraMap_one {R : Type*} [CommRing R] (P : Parameters R) :
    Function.Bijective (algebraMap R (BMWAlgebra P 1)) := by
  have h0 (x : Generator 1) : False := by rcases x with i | i | i <;> exact i.elim0
  let f : BMWAlgebra P 1 →ₐ[R] R := lift P 1 ⟨fun x => (h0 x).elim, fun x y h => by
    cases h <;> exact Fin.elim0 ‹_›⟩
  have h1 : (Algebra.ofId R (BMWAlgebra P 1)).comp f = AlgHom.id R _ :=
    BMWAlgebra.algHom_ext fun x => (h0 x).elim
  exact ⟨Function.LeftInverse.injective (g := f) f.commutes,
    fun x => ⟨f x, DFunLike.congr_fun h1 x⟩⟩

/-- When the skein parameter is invertible, the algebra is the official algebra `BMWAlgebraB`. -/
theorem exists_algEquiv (P : Parameters R) (z : Rˣ) (h : P.z = z) (n : ℕ) :
    ∃ φ : BMWAlgebra P n ≃ₐ[R] BMWAlgebraB R P.a z n,
      (∀ i, φ (BMWAlgebra.mk P n (FreeAlgebra.ι R (.g i))) = BMWAlgebraB.g P.a z i) ∧
      ∀ i, φ (BMWAlgebra.mk P n (FreeAlgebra.ι R (.e i))) = BMWAlgebraB.e P.a z i := by
  let mk := BMWAlgebra.mk P n
  have hmk : ∀ {x y}, Rel P n x y → mk x = mk y := BMWAlgebra.mk_eq_mk
  let f := lift P n ⟨values (BMWAlgebraB.g P.a z) (BMWAlgebraB.e P.a z), respects
    (fun i j h => (BMWAlgebraB.dist_eq_one_iff.1 h).elim (BMWAlgebraB.g_braid _ _ i j)
      fun h => (BMWAlgebraB.g_braid _ _ j i h).symm)
    (fun i j h => (BMWAlgebraB.two_le_dist_iff.1 h).elim (BMWAlgebraB.g_comm _ _ i j)
      fun h => (BMWAlgebraB.g_comm _ _ j i h).symm)
    (fun i j h => (BMWAlgebraB.two_le_dist_iff.1 h).elim (BMWAlgebraB.g_e_comm _ _ i j)
      fun h => (BMWAlgebraB.e_g_comm _ _ j i h).symm)
    (fun i j h => (BMWAlgebraB.two_le_dist_iff.1 h).elim (BMWAlgebraB.e_comm _ _ i j)
      fun h => (BMWAlgebraB.e_comm _ _ j i h).symm)
    (fun i => h ▸ BMWAlgebraB.skein _ _ i)
    (fun i j h => BMWAlgebraB.e_e_e _ _ i j (BMWAlgebraB.dist_eq_one_iff.1 h))
    (fun i j h => BMWAlgebraB.g_g_e _ _ i j (BMWAlgebraB.dist_eq_one_iff.1 h))
    (fun i j h => BMWAlgebraB.e_g_g _ _ i j (BMWAlgebraB.dist_eq_one_iff.1 h))
    (BMWAlgebraB.g_mul_e _ _) (BMWAlgebraB.e_mul_g _ _)
    (fun i j h => BMWAlgebraB.e_g_e _ _ i j (BMWAlgebraB.dist_eq_one_iff.1 h))
    (fun i => loop_eq_delta P z h ▸ BMWAlgebraB.e_mul_e _ _ i)⟩
  let G : Fin (n - 1) → (BMWAlgebra P n)ˣ := fun i =>
    ⟨mk (FreeAlgebra.ι R (.g i)), mk (FreeAlgebra.ι R (.gInv i)),
      by rw [← map_mul, hmk (.g_mul_gInv i), map_one],
      by rw [← map_mul, hmk (.gInv_mul_g i), map_one]⟩
  let E : Fin (n - 1) → BMWAlgebra P n := fun i => mk (FreeAlgebra.ι R (.e i))
  let f' := BMWAlgebraB.lift P.a z G E
    (fun i => by
      have h1 := hmk (.skein i)
      rw [map_add, map_smul, map_add, map_one, h] at h1
      exact h1)
    (fun i j h => by
      simpa only [map_mul] using hmk (.braid i j (BMWAlgebraB.dist_eq_one_iff.2 (Or.inl h))))
    (fun i j h => by
      simpa only [map_mul] using hmk (.g_comm i j (BMWAlgebraB.two_le_dist_iff.2 (Or.inl h))))
    (fun i j h => by simpa only [map_mul] using hmk (.e_e_e i j (BMWAlgebraB.dist_eq_one_iff.2 h)))
    (fun i j h => by simpa only [map_mul] using hmk (.g_g_e i j (BMWAlgebraB.dist_eq_one_iff.2 h)))
    (fun i j h => by simpa only [map_mul] using hmk (.e_g_g i j (BMWAlgebraB.dist_eq_one_iff.2 h)))
    (fun i => by simpa only [map_mul, map_smul] using hmk (.g_mul_e i))
    (fun i => by simpa only [map_mul, map_smul] using hmk (.e_mul_g i))
    (fun i j h => by
      simpa only [map_mul, map_smul] using hmk (.e_g_e i j (BMWAlgebraB.dist_eq_one_iff.2 h)))
  have hg : ∀ i, f (mk (FreeAlgebra.ι R (.g i))) = BMWAlgebraB.g P.a z i := fun i =>
    lift_apply P _ (.g i)
  have he : ∀ i, f (mk (FreeAlgebra.ι R (.e i))) = BMWAlgebraB.e P.a z i := fun i =>
    lift_apply P _ (.e i)
  have hg' : ∀ i, f (mk (FreeAlgebra.ι R (.gInv i))) =
      ((BMWAlgebraB.g P.a z i)⁻¹ : (BMWAlgebraB R P.a z n)ˣ) := fun i => lift_apply P _ (.gInv i)
  refine ⟨AlgEquiv.ofAlgHom f f' ?_ ?_, hg, he⟩
  · refine BMWAlgebraB.algHom_ext _ _ (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, BMWAlgebraB.lift_g, AlgHom.id_apply]
      exact hg i
    · rw [AlgHom.comp_apply, BMWAlgebraB.lift_e, AlgHom.id_apply]
      exact he i
  · refine BMWAlgebra.algHom_ext fun x => ?_
    change f' (f (mk (FreeAlgebra.ι R x))) = mk (FreeAlgebra.ι R x)
    cases x with
    | g i => rw [hg, BMWAlgebraB.lift_g]
    | gInv i =>
      rw [hg', BMWAlgebraB.lift_g_inv]
      rfl
    | e i => rw [he, BMWAlgebraB.lift_e]

end relations

section temperleyLieb

variable {k : Type*} [CommRing k] (A : kˣ)

/-- The relations between a crossing `a + b x` of the Kauffman bracket and elements `x`, `y` with
the relations of the Temperley–Lieb algebra. -/
private theorem bracket_identities {S : Type*} [Ring S] [Algebra k S] {a b d : k} {x : S}
    (hab : a * b = 1) (hd : d = -a ^ 2 - b ^ 2) (hx : x * x = d • x) :
    (a • 1 + b • x) * x = (-b ^ 3) • x ∧ x * (a • 1 + b • x) = (-b ^ 3) • x ∧
    ∀ y : S, x * y * x = x →
      (a • 1 + b • x) * (a • 1 + b • y) * x = y * x ∧
      x * (a • 1 + b • y) * (a • 1 + b • x) = x * y ∧
      x * (a • 1 + b • y) * x = (-a ^ 3) • x := by
  have h1 : (a + b * d) = -b ^ 3 := by
    rw [hd]
    linear_combination (-a) * hab
  refine ⟨?_, ?_, fun y hxy => ⟨?_, ?_, ?_⟩⟩
  · rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hx, smul_smul, ← add_smul, h1]
  · rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, hx, smul_smul, ← add_smul, h1]
  · simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hx,
      hxy]
    rw [hd]
    linear_combination (norm := module) hab • (y * x) - ((a ^ 2 + b ^ 2) * hab) • x
  · simp only [add_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hx, hxy]
    rw [hd]
    linear_combination (norm := module) hab • (x * y) - ((a ^ 2 + b ^ 2) * hab) • x
  · simp only [add_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hx, hxy]
    rw [hd]
    linear_combination (norm := module) -(b * hab) • x

/-- The kink parameter `-A³` and its inverse. -/
private theorem val_kink : ((-A ^ 3 : kˣ) : k) = -(A : k) ^ 3 ∧
    (((-A ^ 3)⁻¹ : kˣ) : k) = -((A⁻¹ : kˣ) : k) ^ 3 := by
  rw [inv_neg, ← inv_pow, Units.val_neg, Units.val_neg, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]
  exact ⟨rfl, rfl⟩

/-- The parameters of the Kauffman bracket with the variable `A`: a kink has the value `-A³`, and
the skein parameter `A + A⁻¹` need not be invertible. -/
noncomputable def bracket : Parameters k where
  a := -A ^ 3
  z := A + ((A⁻¹ : kˣ) : k)
  δ := bracketLoop A
  a_add_inv := by
    have hab : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
    rw [(val_kink A).1, (val_kink A).2, bracketLoop]
    linear_combination ((A : k) + ((A⁻¹ : kˣ) : k)) * hab

/-- **The Temperley–Lieb algebra is a quotient of a Birman–Murakami–Wenzl algebra**: the crossings
of the Kauffman bracket and the diagrams with one cup and one cap satisfy the defining relations. -/
theorem exists_algHom_temperleyLieb (n : ℕ) :
    ∃ φ : BMWAlgebra (bracket A) n →ₐ[k] TL k (bracketLoop A) n,
      (∀ i : Fin (n - 1), φ (BMWAlgebra.mk (bracket A) n (FreeAlgebra.ι k (.g i))) =
        TemperleyLieb.crossing A i (Nat.add_lt_of_lt_sub i.2)) ∧
      ∀ i : Fin (n - 1), φ (BMWAlgebra.mk (bracket A) n (FreeAlgebra.ι k (.e i))) =
        TL.gen k (bracketLoop A) i (Nat.add_lt_of_lt_sub i.2) := by
  have hab : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have hba : ((A⁻¹ : kˣ) : k) * (A : k) = 1 := A.inv_mul
  have hd : bracketLoop A = -(A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2 := rfl
  have hd' : bracketLoop A = -((A⁻¹ : kˣ) : k) ^ 2 - (A : k) ^ 2 := by rw [hd]; ring
  let E : Fin (n - 1) → TL k (bracketLoop A) n := fun i =>
    TL.gen k (bracketLoop A) i (Nat.add_lt_of_lt_sub i.2)
  have hsq : ∀ i, E i * E i = bracketLoop A • E i := fun i => TL.gen_mul_self _ _
  have heee : ∀ i j : Fin (n - 1), Nat.dist i j = 1 → E i * E j * E i = E i := fun i j h =>
    TL.gen_mul_gen_mul_gen _ _ _ _ (BMWAlgebraB.dist_eq_one_iff.1 h)
  have hee : ∀ i j : Fin (n - 1), 2 ≤ Nat.dist i j → Commute (E i) (E j) := fun i j h =>
    (BMWAlgebraB.two_le_dist_iff.1 h).elim (fun h => TL.gen_mul_gen_comm _ _ _ h)
      fun h => (TL.gen_mul_gen_comm _ _ _ h).symm
  let G : Fin (n - 1) → (TL k (bracketLoop A) n)ˣ := fun i =>
    ⟨(A : k) • 1 + ((A⁻¹ : kˣ) : k) • E i, ((A⁻¹ : kˣ) : k) • 1 + (A : k) • E i,
      _root_.TemperleyLieb.affine_mul_inverse hab hd (hsq i),
      _root_.TemperleyLieb.affine_mul_inverse hba hd' (hsq i)⟩
  have hGc : ∀ i x, Commute (E i) x → Commute (G i : TL k (bracketLoop A) n) x := fun i x h =>
    ((Commute.one_left x).smul_left _).add_left (h.smul_left _)
  refine ⟨lift (bracket A) n ⟨values G E, respects ?_ ?_ ?_ ?_ ?_ heee ?_ ?_ ?_ ?_ ?_ hsq⟩,
    fun i => lift_apply _ _ (.g i), fun i => lift_apply _ _ (.e i)⟩
  · exact fun i j h => _root_.TemperleyLieb.affine_braid hab hd (hsq i) (hsq j) (heee i j h)
      (heee j i (by rwa [Nat.dist_comm]))
  · exact fun i j h => hGc i _ (hGc j _ (hee i j h).symm).symm
  · exact fun i j h => hGc i _ (hee i j h)
  · exact hee
  · intro i
    change (A : k) • (1 : TL k (bracketLoop A) n) + ((A⁻¹ : kˣ) : k) • E i +
      (((A⁻¹ : kˣ) : k) • 1 + (A : k) • E i) = ((A : k) + ((A⁻¹ : kˣ) : k)) • (1 + E i)
    module
  · exact fun i j h => ((bracket_identities hab hd (hsq i)).2.2 (E j) (heee i j h)).1
  · exact fun i j h => ((bracket_identities hab hd (hsq i)).2.2 (E j) (heee i j h)).2.1
  · exact fun i => (val_kink A).2 ▸ (bracket_identities hab hd (hsq i)).1
  · exact fun i => (val_kink A).2 ▸ (bracket_identities hab hd (hsq i)).2.1
  · exact fun i j h => (val_kink A).1 ▸
      ((bracket_identities hab hd (hsq i)).2.2 (E j) (heee i j h)).2.2

end temperleyLieb

end Published2.BMWPresentationSanity
