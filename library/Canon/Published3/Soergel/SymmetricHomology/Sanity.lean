import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Demazure
import Canon.Published3.Soergel.SymmetricHomology

/-!
# Tests for the triply graded homology of a symmetric bimodule

The isomorphism reads the coefficients of a cycle off. For the polynomial ring it gives the binomial
coefficients as the ranks in polynomial degree zero. Both conditions are needed: there is no such
isomorphism for the polynomial ring whose right action is twisted by a transposition, nor for the
complex given by the identity of the polynomial ring.
-/

namespace Published3.Soergel.SymmetricHomologySanity

open _root_.Soergel _root_.Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The member at `I` of the family that belongs to a class is the coefficient of `⌊I⌋` in any cycle
of this class. -/
theorem symmetricTripleHomology_symm_apply (M : BimoduleComplex k n) (hx : M.xl = M.xr)
    (hd : M.d = 0) (i p b : ℤ) (z : M.hochschildCycles i p b)
    (hz : hochschildHomology.mk M i p b z ∈
      LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl))
    (I : {I : Finset (Fin n) // (I.card : ℤ) = i}) :
    ((symmetricTripleHomology M hx hd i p b).symm (Submodule.Quotient.mk ⟨_, hz⟩) I : M.carrier) =
      (z : Finset (Fin n) → M.carrier) I := by
  have hz1 := M.mem_koszulChains.mp (Submodule.mem_inf.mp z.2).1
  have h : symmetricTripleHomology M hx hd i p b (fun I => ⟨(z : Finset (Fin n) → M.carrier) I.1,
      (hz1 I.1).1 I.2⟩) = Submodule.Quotient.mk ⟨_, hz⟩ := by
    refine congrArg (Submodule.mkQ _) (Subtype.ext (congrArg (hochschildHomology.mk M i p b)
      (Subtype.ext (funext fun J => ?_))))
    rw [LinearMap.codRestrict_apply, familyChain, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hJ
    · rfl
    · exact ((hz1 J).2 hJ).symm
  rw [← h, LinearEquiv.symm_apply_apply]

/-- In polynomial degree zero the triply graded homology of the polynomial ring in `n` variables has
the ranks of the exterior algebra on `n` generators. -/
theorem finrank_tripleHomology_regular_zero [Nontrivial k] (i : ℕ) :
    Module.finrank k (tripleHomology (regular k n) i 0 0) = n.choose i := by
  have : Module.Free k ((regular k n).piece 0 0) := free_polyPiece k n 0
  have : Module.Finite k ((regular k n).piece 0 0) := finite_polyPiece k n 0
  have h0 : Module.finrank k ((regular k n).piece 0 0) = 1 :=
    (finrank_polyPiece k n 0).trans (Nat.multichoose_zero_right n)
  rw [← (symmetricTripleHomology (regular k n) rfl rfl i 0 0).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, h0, smul_eq_mul, mul_one,
    Fintype.card_congr (Equiv.subtypeEquivRight fun I => Nat.cast_inj (R := ℤ)),
    Fintype.card_finset_len, Fintype.card_fin]

/-- If a variable acts in the same way from both sides on zero alone, there is no cycle of the top
Hochschild degree but zero. -/
theorem eq_zero_of_mem_hochschildCycles_top (M : BimoduleComplex k n) (j : Fin n)
    (hj : ∀ m, M.xl j m = M.xr j m → m = 0) (p b : ℤ) (f : Finset (Fin n) → M.carrier)
    (hf : f ∈ M.hochschildCycles n p b) : f = 0 := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hf
  funext I
  by_cases hI : I = Finset.univ
  · have h3 : M.hochschildDiff f (Finset.univ.erase j) = 0 :=
      congrFun (LinearMap.mem_ker.mp h2) (Finset.univ.erase j)
    have h4 : ((Finset.univ : Finset (Fin n)).erase j)ᶜ = {j} := by
      ext i
      simp
    rw [hochschildDiff, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, h4, Finset.sum_singleton,
      Finset.insert_erase (Finset.mem_univ j)] at h3
    rw [hI]
    refine hj _ (sub_eq_zero.mp ?_)
    rcases neg_one_pow_eq_or ℤ ((Finset.univ.filter fun i => i < j).card) with h | h
    · rwa [h, one_smul, LinearMap.sub_apply] at h3
    · rwa [h, neg_one_smul, neg_eq_zero, LinearMap.sub_apply] at h3
  · exact (M.mem_koszulChains.mp h1 I).2 fun h => hI
      (Finset.eq_univ_of_card I (by rw [Fintype.card_fin]; exact_mod_cast h))

/-- The two actions have to agree: on the polynomial ring in two variables that are exchanged by the
right action the homology of Hochschild degree two vanishes. -/
theorem isEmpty_equiv_twistedRegular :
    IsEmpty (({I : Finset (Fin 2) // (I.card : ℤ) = 2} →
      (twistedRegular ℚ 2 (Equiv.swap 0 1)).piece 0 0) ≃ₗ[ℚ]
        tripleHomology (twistedRegular ℚ 2 (Equiv.swap 0 1)) 2 0 0) := by
  refine ⟨fun e => ?_⟩
  have h0 : ∀ m : MvPolynomial (Fin 2) ℚ, MvPolynomial.X 0 * m = MvPolynomial.X 1 * m → m = 0 :=
    fun m hm => (isRegular_X_sub_X (k := ℚ) (zero_ne_one (α := Fin 2))).left
      (by simp only [sub_mul, hm, sub_self, mul_zero])
  have hz : ∀ x : tripleHomology (twistedRegular ℚ 2 (Equiv.swap 0 1)) 2 0 0, x = 0 := by
    intro x
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective _ 2 0 0 y
    have hf0 := eq_zero_of_mem_hochschildCycles_top (twistedRegular ℚ 2 (Equiv.swap 0 1)) 0 h0 0 0 f
      hf
    subst hf0
    exact map_zero (Submodule.mkQ _)
  let u : {I : Finset (Fin 2) // (I.card : ℤ) = 2} →
      (twistedRegular ℚ 2 (Equiv.swap 0 1)).piece 0 0 := fun _ => ⟨_, one_mem_polyPiece ℚ 2⟩
  have hu : u = 0 := e.injective ((hz _).trans (map_zero e).symm)
  exact one_ne_zero (α := MvPolynomial (Fin 2) ℚ)
    (congrArg Subtype.val (congrFun hu ⟨Finset.univ, by simp⟩))

/-- The differential has to vanish: the identity of the polynomial ring is a complex without
homology. -/
theorem isEmpty_equiv_identityCone :
    IsEmpty (({I : Finset (Fin 1) // (I.card : ℤ) = 0} → (identityCone ℚ 1).piece 0 (-1)) ≃ₗ[ℚ]
      tripleHomology (identityCone ℚ 1) 0 0 (-1)) := by
  refine ⟨fun e => ?_⟩
  have hz : ∀ x : tripleHomology (identityCone ℚ 1) 0 0 (-1), x = 0 := by
    intro x
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective _ 0 0 (-1) y
    have hy1 := (hochschildHomology.mk_eq_zero_iff _ _ _ _ _).mp (LinearMap.mem_ker.mp hy)
    obtain ⟨g, -, hg⟩ := hy1
    rw [hochschildDiff_eq_zero rfl, LinearMap.zero_apply] at hg
    have hf0 : f = 0 := by
      funext I
      have h1 : ((identityCone ℚ 1).d (f I)) = 0 := (congrFun hg I).symm
      have h2 : f I ∈ (identityCone ℚ 1).piece 0 (-1) := by
        have h3 := ((identityCone ℚ 1).mem_koszulChains.mp (Submodule.mem_inf.mp hf).1) I
        by_cases hI : (I.card : ℤ) = 0
        · exact h3.1 hI
        · rw [h3.2 hI]
          exact zero_mem _
      exact Prod.ext (congrArg Prod.snd h1) ((mem_identityCone_piece ℚ 1 0 (-1) _).mp h2).2
    subst hf0
    exact map_zero (Submodule.mkQ _)
  let u : {I : Finset (Fin 1) // (I.card : ℤ) = 0} → (identityCone ℚ 1).piece 0 (-1) := fun _ =>
    ⟨(1, 0), (mem_identityCone_piece ℚ 1 0 (-1) _).mpr ⟨one_mem_polyPiece ℚ 1, zero_mem _⟩⟩
  have hu : u = 0 := e.injective ((hz _).trans (map_zero e).symm)
  exact one_ne_zero (α := MvPolynomial (Fin 1) ℚ)
    (congrArg Prod.fst (congrArg Subtype.val (congrFun hu ⟨∅, rfl⟩)))

end Published3.Soergel.SymmetricHomologySanity
