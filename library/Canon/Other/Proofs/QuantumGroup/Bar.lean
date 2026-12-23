import Canon.Other.Proofs.QuantumGroup.Basic
import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Embedding

/-!
# The bar involution of a quantum group

Over `ℚ(q)` the quantum group of a root datum has the bar involution, which fixes `E i` and `F i`
and inverts `K γ` and `q`; on `U⁻` it is the bar involution of Lusztig's algebra `f`.

## Main definitions

* `Canon.QuantumGroup.bar`
-/

noncomputable section

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace QuantumGroup

/-- A ring homomorphism that is semilinear for `q ↦ q⁻¹` takes a quantum Serre element to the
quantum Serre element of the images. -/
lemma map_quantumSerre_of_semilinear {A B : Type*} [Ring A] [Algebra (RatFunc ℚ) A] [Ring B]
    [Algebra (RatFunc ℚ) B] (φ : A →+* B) (hφ : ∀ c x, φ (c • x) = barQ c • φ x) (x : I → A)
    (i j : I) :
    φ (D.quantumSerre qVar x i j) = D.quantumSerre qVar (fun l => φ (x l)) i j := by
  simp only [CartanDatum.quantumSerre, map_sum, hφ, map_mul, map_pow]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show barQ (qBinom (qVar ^ D.d i) (1 - D.a i j).toNat s) =
    qBinom (qVar ^ D.d i) (1 - D.a i j).toNat s from ?_, map_neg, map_one]
  rw [show barQ _ = (barQ.toRingHom : RatFunc ℚ →+* RatFunc ℚ) _ from rfl, map_qBinom,
    ← qBinom_inv (qVar ^ D.d i)]
  congr 1
  ext
  simp [← inv_pow]

variable {X : Type*} [AddCommGroup X] {R : RootDatum D X}

/-- The image of a free generator under the bar involution. -/
def barGenerator : I ⊕ I ⊕ X → QuantumGroup R qVar :=
  Sum.elim E (Sum.elim F fun γ => K (-γ))

/-- The semilinear map from the monoid algebra on words, `c • w ↦ barQ c • w̄`. -/
def barWords : MonoidAlgebra (RatFunc ℚ) (FreeMonoid (I ⊕ I ⊕ X)) →+* QuantumGroup R qVar :=
  MonoidAlgebra.liftNCRingHom
    ((algebraMap (RatFunc ℚ) (QuantumGroup R qVar)).comp barQ.toRingHom)
    (FreeMonoid.lift barGenerator) fun x _ => Algebra.commute_algebraMap_left (barQ x) _

/-- The semilinear map from the free algebra on the generators. -/
def freeBar : R.QuantumGroupFree (RatFunc ℚ) →+* QuantumGroup R qVar :=
  barWords.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom.toRingHom

@[simp] lemma freeBar_algebraMap (r : RatFunc ℚ) :
    freeBar (R := R) (algebraMap (RatFunc ℚ) _ r) =
      algebraMap (RatFunc ℚ) (QuantumGroup R qVar) (barQ r) := by
  simp [freeBar, barWords, MonoidAlgebra.liftNCRingHom,
    FreeAlgebra.equivMonoidAlgebraFreeMonoid]

@[simp] lemma freeBar_ι (a : I ⊕ I ⊕ X) :
    freeBar (R := R) (FreeAlgebra.ι (RatFunc ℚ) a) = barGenerator a := by
  simp [freeBar, barWords, MonoidAlgebra.liftNCRingHom, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

lemma freeBar_smul (c : RatFunc ℚ) (x : R.QuantumGroupFree (RatFunc ℚ)) :
    freeBar (c • x) = barQ c • freeBar x := by
  rw [Algebra.smul_def, map_mul, freeBar_algebraMap, ← Algebra.smul_def]

lemma freeBar_rel {a b : R.QuantumGroupFree (RatFunc ℚ)} (h : R.freeRel qVar a b) :
    freeBar a = freeBar b := by
  cases h with
  | K_zero => simp [barGenerator]
  | K_add γ δ => simp [barGenerator, K_mul_K, neg_add_rev, add_comm]
  | K_mul_E γ i =>
    simp only [map_mul, freeBar_smul, freeBar_ι, barGenerator, Sum.elim_inl, Sum.elim_inr,
      barQ_qVar_zpow, K_mul_E, map_neg, mul_neg]
  | K_mul_F γ i =>
    simp only [map_mul, freeBar_smul, freeBar_ι, barGenerator, Sum.elim_inl, Sum.elim_inr,
      barQ_qVar_zpow, K_mul_F, map_neg, mul_neg]
  | E_mul_F_self i =>
    simp only [map_sub, map_mul, freeBar_smul, freeBar_ι, barGenerator, Sum.elim_inl,
      Sum.elim_inr, neg_neg, E_mul_F_self, Ki_eq, map_inv₀]
    rw [show ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        ((qVar ^ (D.d i : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) by rw [zpow_natCast],
      show (((qVar ^ D.d i : (RatFunc ℚ)ˣ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        ((qVar ^ (-(D.d i : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) by rw [zpow_neg, zpow_natCast],
      barQ_qVar_zpow, barQ_qVar_zpow, neg_neg, ← neg_sub (K (R.root i)), smul_neg,
      ← neg_smul, neg_inv, neg_sub]
  | E_mul_F_ne i j h => simp [barGenerator, E_mul_F_of_ne h]
  | serre_E i j h =>
    rw [map_zero, map_quantumSerre_of_semilinear _ freeBar_smul]
    simpa [barGenerator] using quantumSerre_E (R := R) (q := qVar) h
  | serre_F i j h =>
    rw [map_zero, map_quantumSerre_of_semilinear _ freeBar_smul]
    simpa [barGenerator] using quantumSerre_F (R := R) (q := qVar) h

/-- The bar involution of the quantum group over `ℚ(q)`: the ring automorphism that fixes every
`E i` and `F i`, sends `K γ` to `K (-γ)` and `q` to `q⁻¹`.


-/
def bar : QuantumGroup R qVar →+* QuantumGroup R qVar :=
  RingQuot.lift ⟨freeBar, fun _ _ hab => freeBar_rel hab⟩

lemma bar_mk (a : R.QuantumGroupFree (RatFunc ℚ)) : bar (mk R qVar a) = freeBar a := by
  have e : mk R qVar a = RingQuot.mkRingHom (R.freeRel qVar) a :=
    RingHom.congr_fun (RingQuot.mkAlgHom_coe (RatFunc ℚ) (R.freeRel qVar)) a
  rw [e]
  exact RingQuot.lift_mkRingHom_apply _ _ _

@[simp] lemma bar_algebraMap (r : RatFunc ℚ) :
    bar (algebraMap (RatFunc ℚ) (QuantumGroup R qVar) r) = algebraMap _ _ (barQ r) := by
  rw [← (mk R qVar).commutes, bar_mk, freeBar_algebraMap]

@[simp] lemma bar_E (i : I) : bar (E i : QuantumGroup R qVar) = E i := by
  simp [E, bar_mk, barGenerator]

@[simp] lemma bar_F (i : I) : bar (F i : QuantumGroup R qVar) = F i := by
  simp [F, bar_mk, barGenerator]

@[simp] lemma bar_K (γ : X) : bar (K γ : QuantumGroup R qVar) = K (-γ) := by
  simp [K, bar_mk, barGenerator]

lemma bar_smul (c : RatFunc ℚ) (x : QuantumGroup R qVar) : bar (c • x) = barQ c • bar x := by
  rw [Algebra.smul_def, map_mul, bar_algebraMap, ← Algebra.smul_def]

/-- Induction on the structure of an element of the quantum group. -/
lemma induction_generators {k : Type*} [Field k] {q : kˣ} {motive : QuantumGroup R q → Prop}
    (algebraMap : ∀ r, motive (algebraMap k (QuantumGroup R q) r))
    (E : ∀ i, motive (E i)) (F : ∀ i, motive (F i)) (K : ∀ γ, motive (K γ))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b)) (x : QuantumGroup R q) : motive x := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (R.freeRel q) x
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap r
  | grade1 g => rcases g with i | i | γ; exacts [E i, F i, K γ]
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

@[simp] lemma bar_bar (x : QuantumGroup R qVar) : bar (bar x) = x := by
  induction x using induction_generators with
  | algebraMap r => simp
  | E i => simp
  | F i => simp
  | K γ => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- On `U⁻` the bar involution is the bar involution of `f`. -/
lemma toQuantumGroup_bar (x : NegativeHalf D) :
    NegativeHalf.toQuantumGroup R (NegativeHalf.bar x) = bar (NegativeHalf.toQuantumGroup R x) := by
  induction x using NegativeHalf.induction with
  | algebraMap r => simp
  | theta i => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

end QuantumGroup

end Canon
