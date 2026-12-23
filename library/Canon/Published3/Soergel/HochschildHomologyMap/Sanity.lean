/-
Tests for the functoriality and the additivity of Hochschild homology.
-/
import Canon.Published3.Soergel.HochschildHomologyMap
import Canon.Published3.Soergel.CrossingAbsorption
import Canon.Soergel.Bimodule.Sanity
import Canon.Soergel.HochschildHomology.Sanity

/-!
# Tests for the functoriality and the additivity of Hochschild homology

Hochschild homology takes identities to identities and composites to composites, it is the given map
on coinvariants, and for the differential of a complex it is the map from which triply graded
homology is made. The bimodule `B_i ⊗ B_i` is the sum of `B_i(1)` and `B_i(-1)`, and its homology is
the product of theirs, while `B_1` on two strands is no sum of shifted copies of the polynomial
ring.
-/

namespace Published3.HochschildHomologyMapSanity

open scoped TensorProduct
open Soergel Soergel.BimoduleComplex CrossingAbsorption

variable {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n}

/-- The identity induces the identity. -/
theorem map_id (M : BimoduleComplex k n) (i p b : ℤ) :
    hochschildHomologyMap (IsBimodHom.id M) i p b p b (add_zero p) (add_zero b) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := hochschildHomology.mk_surjective M i p b x
  rfl

/-- A composite induces the composite. -/
theorem map_comp {s t s' t' : ℤ} {f : M.carrier →ₗ[k] N.carrier} {g : N.carrier →ₗ[k] P.carrier}
    (hf : IsBimodHom M N s t f) (hg : IsBimodHom N P s' t' g) (i p b p' b' p'' b'' : ℤ)
    (hp : p + s = p') (hb : b + t = b') (hp' : p' + s' = p'') (hb' : b' + t' = b'') :
    hochschildHomologyMap (hg.comp hf) i p b p'' b'' (by omega) (by omega) =
      hochschildHomologyMap hg i p' b' p'' b'' hp' hb' ∘ₗ
        hochschildHomologyMap hf i p b p' b' hp hb := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := hochschildHomology.mk_surjective M i p b x
  rfl

/-- In Hochschild degree zero the class of `m` goes to the class of `f m`. -/
theorem map_zeroClass {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N s t f)
    {p b p' b' : ℤ} (hp : p + s = p') (hb : b + t = b') (m : M.piece p b) (m' : N.piece p' b')
    (hm : f m = m') :
    hochschildHomologyMap hf 0 p b p' b' hp hb (HochschildHomologySanity.zeroClass M p b m) =
      HochschildHomologySanity.zeroClass N p' b' m' := by
  refine congrArg (hochschildHomology.mk N 0 p' b') (Subtype.ext (funext fun I => ?_))
  change f ((Pi.single ∅ (m : M.carrier) : Finset (Fin n) → M.carrier) I) =
    (Pi.single ∅ (m' : N.carrier) : Finset (Fin n) → N.carrier) I
  by_cases hI : I = ∅
  · rw [hI, Pi.single_eq_same, Pi.single_eq_same, hm]
  · rw [Pi.single_eq_of_ne hI, Pi.single_eq_of_ne hI, map_zero]

/-- For the differential it is the map of the complex of Hochschild homology groups. -/
theorem map_d (M : BimoduleComplex k n) (i p b b' : ℤ) (hb : b + 1 = b') :
    hochschildHomologyMap (IsBimodHom.d M) i p b p b' (add_zero p) hb =
      Soergel.hochschildHomologyMap M i p b b' hb :=
  rfl

/-- The isomorphism for a sum of shifted bimodules sends the classes of cycles of the summands to
the class of the sum of their images. -/
theorem hochschildHomologyEquiv_mk {ι : Type} [Fintype ι] {Q : ι → BimoduleComplex k n}
    {s t : ι → ℤ} {f : ∀ r, (Q r).carrier →ₗ[k] M.carrier} (h : IsShiftedSum M Q s t f) (i p b : ℤ)
    (c : ∀ r, (Q r).hochschildCycles i (p - s r) (b - t r)) (c' : M.hochschildCycles i p b)
    (hc : ∀ I, c'.1 I = ∑ r, f r ((c r).1 I)) :
    h.hochschildHomologyEquiv i p b
        (fun r => hochschildHomology.mk (Q r) i (p - s r) (b - t r) (c r)) =
      hochschildHomology.mk M i p b c' := by
  refine (LinearMap.sum_apply _ _ _).trans ((map_sum (hochschildHomology.mk M i p b)
    (fun r => ⟨(f r).compLeft (Finset (Fin n)) (c r), compLeft_mem_hochschildCycles
      (h.isBimodHom r) (sub_add_cancel _ _) (sub_add_cancel _ _) (c r) (c r).2⟩) _).symm.trans
        (congrArg _ (Subtype.ext (funext fun I => ?_))))
  rw [hc]
  simp

/-- The projection of `B_i ⊗ B_i` to the summand `B_i(-1)` vanishes on the summand `B_i(1)`. -/
theorem mergeMap_splitMap (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (b : (soergel k n i).carrier) : mergeMap k n i (splitMap k n i b) = 0 := by
  induction b using soergel_induction with
  | mk f h =>
    rw [splitMap_mk, mergeMap_tmul, mul_one, demazure_one (lo_ne_hi n i), zero_mul, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The bimodule `B_i ⊗ B_i` is the sum of `B_i(-1)` and `B_i(1)`. -/
theorem isShiftedSum_soergel_tensor_soergel (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    IsShiftedSum ((soergel k n i).tensor (soergel k n i)) (fun _ : Fin 2 => soergel k n i)
      ![1, -1] ![0, 0] (Fin.cons (inclusionMap k n i) (Fin.cons (splitMap k n i) Fin.elim0)) where
  isBimodHom r := by
    fin_cases r
    · exact isBimodHom_inclusionMap k n i
    · exact isBimodHom_splitMap k n i
  bijective := by
    have hsum (x : Fin 2 → (soergel k n i).carrier) :
        ∑ r, (Fin.cons (inclusionMap k n i) (Fin.cons (splitMap k n i) Fin.elim0) : Fin 2 →
          (soergel k n i).carrier →ₗ[k] ((soergel k n i).tensor (soergel k n i)).carrier) r (x r) =
        inclusionMap k n i (x 0) + splitMap k n i (x 1) := Fin.sum_univ_two _
    refine ⟨fun x y h => ?_, fun t => ?_⟩
    · have h' := (hsum x).symm.trans (h.trans (hsum y))
      have h0 := congrArg (mergeMap k n i) h'
      have h1 := congrArg (fun t => leftUnitInv _ (firstMul k n i (soergel k n i) t)) h'
      simp only [map_add, mergeMap_inclusionMap, mergeMap_splitMap, add_zero] at h0
      simp only [map_add, firstMul_inclusionMap, firstMul_splitMap, zero_add] at h1
      refine funext fun r => ?_
      fin_cases r
      · exact h0
      · exact ((leftUnitEquiv (soergel k n i)).symm_apply_apply (x 1)).symm.trans
          (h1.trans ((leftUnitEquiv (soergel k n i)).symm_apply_apply (y 1)))
    · exact ⟨![mergeMap k n i t, leftUnitInv _ (firstMul k n i (soergel k n i) t)],
        (hsum _).trans (inclusionMap_mergeMap_add k n i t)⟩

/-- So the Hochschild homology of `B_i ⊗ B_i` consists of two copies of that of `B_i`, shifted up
and down by one. -/
theorem nonempty_hochschildHomology_soergel_tensor_soergel (k : Type) [CommRing k] (n : ℕ)
    (i : Fin (n - 1)) (j p b : ℤ) :
    Nonempty ((hochschildHomology (soergel k n i) j (p - 1) b ×
        hochschildHomology (soergel k n i) j (p + 1) b) ≃ₗ[k]
      hochschildHomology ((soergel k n i).tensor (soergel k n i)) j p b) := by
  have key : ∀ p₀ p₁ b₀ b₁ : ℤ, p₀ = p - 1 → p₁ = p + 1 → b₀ = b → b₁ = b →
      ((hochschildHomology (soergel k n i) j p₀ b₀ × hochschildHomology (soergel k n i) j p₁ b₁) ≃ₗ[k]
        hochschildHomology ((soergel k n i).tensor (soergel k n i)) j p b) →
      Nonempty ((hochschildHomology (soergel k n i) j (p - 1) b ×
          hochschildHomology (soergel k n i) j (p + 1) b) ≃ₗ[k]
        hochschildHomology ((soergel k n i).tensor (soergel k n i)) j p b) := by
    rintro _ _ _ _ rfl rfl rfl h e
    subst h
    exact ⟨e⟩
  exact key _ _ _ _ rfl (sub_neg_eq_add p 1) (sub_zero b) (sub_zero b)
    ((LinearEquiv.piFinTwo k fun r : Fin 2 => hochschildHomology (soergel k n i) j
      (p - (![1, -1] : Fin 2 → ℤ) r) (b - (![0, 0] : Fin 2 → ℤ) r)).symm.trans
      ((isShiftedSum_soergel_tensor_soergel k n i).hochschildHomologyEquiv j p b))

/-- The complex `B_i → R(1)`, as a bimodule, is the sum of its two terms, although its differential
does not respect the decomposition. -/
theorem isShiftedSum_positiveEH (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) :
    IsShiftedSum (positiveEH k n i) (fun r => cond r (regular k n) (soergel k n i))
      (fun r => cond r (-1) 0) (fun r => cond r 1 0)
      (Bool.rec (fromBimodule k n i) (fromRing k n i)) where
  isBimodHom r := match r with
    | false => isBimodHom_fromBimodule k n i
    | true => isBimodHom_fromRing k n i
  bijective := by
    have hsum (x : ∀ r, (cond r (regular k n) (soergel k n i)).carrier) :
        ∑ r, (Bool.rec (fromBimodule k n i) (fromRing k n i) : ∀ r,
          (cond r (regular k n) (soergel k n i)).carrier →ₗ[k] (positiveEH k n i).carrier) r (x r) =
            (x false, x true) :=
      (Fintype.sum_bool _).trans (Prod.ext (zero_add _) (add_zero _))
    refine ⟨fun x y h => ?_, fun t => ⟨Bool.rec t.1 t.2, hsum _⟩⟩
    obtain ⟨h0, h1⟩ := Prod.mk.inj ((hsum x).symm.trans (h.trans (hsum y)))
    exact funext fun r => match r with
      | false => h0
      | true => h1

/-- On two strands the bimodule `B_1` is no sum of shifted copies of the polynomial ring, on which
the left and the right action agree. -/
theorem not_isShiftedSum_regular {ι : Type} [Fintype ι] (s t : ι → ℤ)
    (f : ι → (regular ℚ 2).carrier →ₗ[ℚ] (soergel ℚ 2 0).carrier) :
    ¬ IsShiftedSum (soergel ℚ 2 0) (fun _ => regular ℚ 2) s t f := by
  intro h
  refine BimoduleTests.soergel_xl_ne_xr_rat ?_
  obtain ⟨x, hx⟩ := h.bijective.2 ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[invariants ℚ 2 0] 1)
  rw [← hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun r _ =>
    ((h.isBimodHom r).xl 0 (x r)).symm.trans ((h.isBimodHom r).xr 0 (x r))

end Published3.HochschildHomologyMapSanity
