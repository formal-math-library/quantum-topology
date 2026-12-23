import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.RootVectors
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.GenericAction
import Canon.Other.Proofs.QuantumGroup.Bar

/-!
# The quantum group along a map of fields

A map of fields that takes one parameter to another gives a semilinear ring homomorphism of the
quantum groups with the same values at the generators, and it commutes with the symmetries.

## Main definitions

* `Canon.QuantumGroup.mapParameter`: the homomorphism.

## Main statements

* `Canon.QuantumGroup.mapParameter_rootVectorE`, `mapParameter_rootVectorF`.
-/

noncomputable section

open Finsupp (single)

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {k k' : Type*} [Field k] [Field k'] {q : kˣ} {q' : k'ˣ}

section Hom

variable {X : Type*} [AddCommGroup X] {R : RootDatum D X} (f : k →+* k')
  (hf : f (q : k) = (q' : k'))

/-- The ring homomorphism of quantum groups along a map of fields that takes `q` to `q'`. -/
def mapParameter : QuantumGroup R q →+* QuantumGroup R q' :=
  letI : Algebra k (QuantumGroup R q') :=
    ((algebraMap k' (QuantumGroup R q')).comp f).toAlgebra' fun c => Algebra.commutes (f c)
  (lift (k := k) (A := QuantumGroup R q') E F K fun _ _ h =>
    eq_of_rel (h.mapScalars f hf fun c x => by
      show ((algebraMap k' (QuantumGroup R q')).comp f) c * x = f c • x
      rw [RingHom.comp_apply, Algebra.smul_def])).toRingHom

@[simp] lemma mapParameter_E (i : I) : mapParameter (R := R) f hf (E i) = E i := by
  let : Algebra k (QuantumGroup R q') :=
    ((algebraMap k' (QuantumGroup R q')).comp f).toAlgebra' fun c => Algebra.commutes (f c)
  exact lift_E _ _ _ _ i

@[simp] lemma mapParameter_F (i : I) : mapParameter (R := R) f hf (F i) = F i := by
  let : Algebra k (QuantumGroup R q') :=
    ((algebraMap k' (QuantumGroup R q')).comp f).toAlgebra' fun c => Algebra.commutes (f c)
  exact lift_F _ _ _ _ i

@[simp] lemma mapParameter_K (γ : X) : mapParameter (R := R) f hf (K γ) = K γ := by
  let : Algebra k (QuantumGroup R q') :=
    ((algebraMap k' (QuantumGroup R q')).comp f).toAlgebra' fun c => Algebra.commutes (f c)
  exact lift_K _ _ _ _ γ

@[simp] lemma mapParameter_algebraMap (c : k) :
    mapParameter (R := R) f hf (algebraMap k _ c) = algebraMap k' _ (f c) := by
  let : Algebra k (QuantumGroup R q') :=
    ((algebraMap k' (QuantumGroup R q')).comp f).toAlgebra' fun c => Algebra.commutes (f c)
  exact AlgHom.commutes _ c

lemma mapParameter_smul (c : k) (x : QuantumGroup R q) :
    mapParameter f hf (c • x) = f c • mapParameter f hf x := by
  rw [Algebra.smul_def, map_mul, mapParameter_algebraMap, Algebra.smul_def]

end Hom

variable (f : k →+* k') (hf : f (q : k) = (q' : k')) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
  (hq' : ∀ n : ℕ, 0 < n → q' ^ n ≠ 1)

/-- The homomorphism commutes with `T_i`. -/
lemma mapParameter_braidEquiv (i : I) (x : QuantumGroup D.rootLattice q) :
    mapParameter f hf (braidEquiv D hq i x) = braidEquiv D hq' i (mapParameter f hf x) := by
  have hu : Units.map (f : k →* k') q = q' := Units.ext hf
  have hE : ∀ j, mk D.rootLattice q' (FreeAlgebra.ι _ (Sum.inl j)) = E j := fun _ => rfl
  have hF : ∀ j, mk D.rootLattice q' (FreeAlgebra.ι _ (Sum.inr (Sum.inl j))) = F j := fun _ => rfl
  have hE₀ : ∀ j, mk D.rootLattice q (FreeAlgebra.ι _ (Sum.inl j)) = E j := fun _ => rfl
  have hF₀ : ∀ j, mk D.rootLattice q (FreeAlgebra.ι _ (Sum.inr (Sum.inl j))) = F j := fun _ => rfl
  have hfac : ∀ n, f (qFactorial (q ^ D.d i) n) = qFactorial (q' ^ D.d i) n := fun n => by
    rw [map_qFactorial, map_pow, hu]
  have hz : ∀ z : ℤ, f ((((q ^ D.d i) ^ z : kˣ)) : k) = (((q' ^ D.d i) ^ z : k'ˣ) : k') :=
    fun z => by
      rw [← hu, ← map_pow, ← map_zpow]
      rfl
  induction x using induction_generators with
  | algebraMap r => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]
  | E j =>
    rw [braidEquiv_E, mapParameter_E, braidEquiv_E]
    by_cases h : j = i
    · subst h
      simp [braidE_self]
    · simp only [braidE, RootDatum.braidLift, FreeAlgebra.lift_ι_apply, Sum.elim_inl, if_neg h,
        map_sum, map_smul, map_mul, map_pow, mapParameter_smul, hE, hE₀, mapParameter_E, map_div₀,
        map_neg, map_one, hfac, hz]
  | F j =>
    rw [braidEquiv_F, mapParameter_F, braidEquiv_F]
    by_cases h : j = i
    · subst h
      simp [braidF_self]
    · simp only [braidF, RootDatum.braidLift, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        if_neg h, map_sum, map_smul, map_mul, map_pow, mapParameter_smul, hF, hF₀, mapParameter_F,
        map_div₀, map_neg, map_one, hfac, hz]
  | K γ => simp [braidEquiv_K]

/-- The homomorphism commutes with the symmetry of a word. -/
lemma mapParameter_braidWordEquiv : ∀ (u : List I) (x : QuantumGroup D.rootLattice q),
    mapParameter f hf (braidWordEquiv D hq u x) = braidWordEquiv D hq' u (mapParameter f hf x)
  | [], _ => rfl
  | i :: u, x => (mapParameter_braidEquiv f hf hq hq' i _).trans
      (congrArg _ (mapParameter_braidWordEquiv u x))

include hq hq' in
/-- The homomorphism keeps the root vectors in the `E i`. -/
lemma mapParameter_rootVectorE (w : List I) (r : Fin w.length) :
    mapParameter f hf (rootVectorE D.rootLattice q w r) = rootVectorE D.rootLattice q' w r := by
  rw [rootVectorE_eq_braidWordEquiv w hq r, mapParameter_braidWordEquiv f hf hq hq',
    mapParameter_E, rootVectorE_eq_braidWordEquiv w hq' r]

include hq hq' in
/-- The homomorphism keeps the root vectors in the `F i`. -/
lemma mapParameter_rootVectorF (w : List I) (r : Fin w.length) :
    mapParameter f hf (rootVectorF D.rootLattice q w r) = rootVectorF D.rootLattice q' w r := by
  rw [rootVectorF_eq_braidWordEquiv w hq r, mapParameter_braidWordEquiv f hf hq hq',
    mapParameter_F, rootVectorF_eq_braidWordEquiv w hq' r]

end Canon.QuantumGroup

end
