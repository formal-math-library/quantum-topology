/-
Tests for the non-abelian part of the character variety of a group.
-/
import Canon.Lemmas.Links3.CharacterVariety.TrefoilCharacters
import Canon.Published3.CharacterVariety.NonabelianCharacters
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Tests for `Canon.Published3.CharacterVariety.NonabelianCharacters`

Every character is abelian or non-abelian, and a commutative group has no non-abelian character, so
that it has neither of the two properties.  For the trefoil group `⟨a, b | a b a = b a b⟩` the
non-abelian characters are the zero set of the polynomial `tr (a b) - 1` of the source; they form an
irreducible set, and the character variety has exactly two irreducible components.  These two meet.
The non-abelian part is irreducible exactly when its vanishing ideal is prime.  For the product of
`SL₂(ℂ)` and a group of order two it is not irreducible.
-/

namespace Published3.NonabelianCharactersSanity

open AlgebraicSet CharacterVariety FoxHomology Matrix TrefoilCharacters

variable {G : Type*} [Group G]

/-- Property. Every character is abelian or non-abelian. -/
theorem abelianCharacters_union_nonabelianCharacters :
    abelianCharacters G ∪ nonabelianCharacters G = Set.univ := by
  refine Set.eq_univ_of_forall fun χ => ?_
  obtain ⟨ρ, hρ⟩ := χ.2
  by_cases h : ∀ g h : G, ρ g * ρ h = ρ h * ρ g
  · exact Or.inl ⟨ρ, h, hρ⟩
  · push Not at h
    exact Or.inr ⟨ρ, h, hρ⟩

/-- Failure. A commutative group has no non-abelian character, and has neither property. -/
theorem commGroup (A : Type*) [CommGroup A] :
    nonabelianCharacters A = ∅ ∧ ¬ HasIrreducibleNonabelianPart A ∧
      ¬ HasAbelianAndNonabelianComponent A := by
  have h : nonabelianCharacters A = ∅ := Set.eq_empty_of_forall_notMem fun χ ⟨ρ, ⟨g, k, hgk⟩, _⟩ =>
    hgk (by rw [← map_mul, ← map_mul, mul_comm])
  refine ⟨h, fun hirr => (h ▸ hirr.1 : (∅ : Set (characterSet A)).Nonempty).ne_empty rfl, ?_⟩
  rintro ⟨C, hC, hcomp⟩
  have huniv : abelianCharacters A = Set.univ := by
    simpa [h] using abelianCharacters_union_nonabelianCharacters (G := A)
  have h1 : Set.univ ∈ AlgebraicSet.irreducibleComponents (characterCoordinateRing A) := by
    rw [hcomp, huniv]
    exact Or.inl rfl
  have h2 : C ∈ AlgebraicSet.irreducibleComponents (characterCoordinateRing A) := by
    rw [hcomp]
    exact Or.inr rfl
  exact hC (huniv ▸ (Set.subset_univ C).antisymm (h2.2 h1.1 (Set.subset_univ C)))

/-- Example of the source. The non-abelian characters of the trefoil group are the zeros of the
polynomial `tr (a b) - 1`. -/
theorem nonabelianCharacters_trefoil :
    nonabelianCharacters TrefoilGroup = {χ | χ.1 (gen 0 * gen 1) = 1} :=
  Set.ext exists_not_commute_iff

/-- Example. The non-abelian character variety of the trefoil group is irreducible. -/
theorem hasIrreducibleNonabelianPart_trefoil : HasIrreducibleNonabelianPart TrefoilGroup := by
  rw [HasIrreducibleNonabelianPart, nonabelianCharacters_trefoil, setOf_eq_range]
  exact isIrreducible_range_characterMapB _

/-- Example. The character variety of the trefoil group has two irreducible components, an abelian
and a non-abelian one. -/
theorem hasAbelianAndNonabelianComponent_trefoil :
    HasAbelianAndNonabelianComponent TrefoilGroup := by
  refine ⟨nonabelianCharacters TrefoilGroup, fun h => ?_, ?_⟩
  · exact not_setOf_subset_abelianCharacters (nonabelianCharacters_trefoil ▸ h.le)
  · rw [irreducibleComponents_eq, nonabelianCharacters_trefoil]

/-- A character can be both abelian and non-abelian: for the trefoil group, the one with the value
`√3` at the generators. -/
theorem exists_mem_inter_trefoil :
    (abelianCharacters TrefoilGroup ∩ nonabelianCharacters TrefoilGroup).Nonempty := by
  refine ⟨characterMapB (valueAt abelianFamily (√3 : ℝ)),
    abelianCharacters_eq_range ▸ ⟨_, rfl⟩, nonabelianCharacters_trefoil ▸ ?_⟩
  refine ((character_abelianFamily (√3 : ℝ)).2.2.trans ?_ : _ = (1 : ℂ))
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Property. The non-abelian part is irreducible exactly when its vanishing ideal is prime. -/
theorem hasIrreducibleNonabelianPart_iff_isPrime :
    HasIrreducibleNonabelianPart G ↔
      (vanishingIdeal (characterCoordinateRing G) (nonabelianCharacters G)).IsPrime := by
  let _ := zariskiTopology (characterCoordinateRing G)
  refine ⟨vanishingIdeal_isPrime_of_isIrreducible _, fun h => ⟨?_, ?_⟩⟩
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact h.ne_top (by rw [hempty, vanishingIdeal_empty])
  · refine isPreirreducible_iff_isClosed_union_isClosed.2 fun Z W hZ hW hsub => ?_
    obtain ⟨S, rfl⟩ := (AlgebraicSet.isClosed_iff _ _).1 hZ
    obtain ⟨T, rfl⟩ := (AlgebraicSet.isClosed_iff _ _).1 hW
    by_contra hcon
    simp only [Set.not_subset, not_or, zeroLocus, Set.mem_ofPred_eq, not_forall] at hcon
    obtain ⟨⟨x, hx, f, hf, hfx⟩, y, hy, g, hg, hgy⟩ := hcon
    have hfg : f * g ∈ vanishingIdeal (characterCoordinateRing G) (nonabelianCharacters G) := by
      intro z hz
      rcases hsub hz with h | h
      · simp [h f hf]
      · simp [h g hg]
    rcases h.mem_or_mem hfg with h | h
    · exact hfx (h x hx)
    · exact hgy (h y hy)

/-- The homomorphism from `{1, -1}` to `SL₂(ℂ)` that sends `-1` to minus the identity. -/
def signHom : ℤˣ →* SpecialLinearGroup (Fin 2) ℂ where
  toFun u := ⟨((u : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Int.cast_pow,
      ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by
    change (((u * v : ℤˣ) : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (((u : ℤ) : ℂ) • 1) * (((v : ℤ) : ℂ) • 1)
    rw [smul_mul_smul_comm, one_mul, Units.val_mul, Int.cast_mul])

/-- Failure. The non-abelian character variety of the product of `SL₂(ℂ)` and a group of order two
is not empty and not irreducible: the value at the central element of order two is `2` or `-2`. -/
theorem not_hasIrreducibleNonabelianPart :
    (nonabelianCharacters (SpecialLinearGroup (Fin 2) ℂ × ℤˣ)).Nonempty ∧
      ¬ HasIrreducibleNonabelianPart (SpecialLinearGroup (Fin 2) ℂ × ℤˣ) := by
  have hcomm : ∀ (x : SpecialLinearGroup (Fin 2) ℂ) (u : ℤˣ),
      Commute (MonoidHom.id (SpecialLinearGroup (Fin 2) ℂ) x) (signHom u) := fun x u =>
    Subtype.ext (by
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
      exact (mul_smul_comm _ _ _).trans ((smul_mul_assoc _ _ _).trans
        (congrArg _ ((one_mul _).trans (mul_one _).symm))).symm)
  have hne : sl2Upper (1 : ℂ) * sl2Swap ≠ sl2Swap * sl2Upper 1 := fun h => by
    have h1 := congrArg (fun x : SpecialLinearGroup (Fin 2) ℂ => x.1 0 0) h
    simp [coe_sl2Upper, coe_sl2Swap, Matrix.mul_apply, Fin.sum_univ_two] at h1
  have h1 : characterMapB (MonoidHom.fst (SpecialLinearGroup (Fin 2) ℂ) ℤˣ) ∈
      nonabelianCharacters (SpecialLinearGroup (Fin 2) ℂ × ℤˣ) :=
    ⟨_, ⟨(sl2Upper 1, 1), (sl2Swap, 1), hne⟩, rfl⟩
  have h2 : characterMapB (MonoidHom.noncommCoprod _ signHom hcomm) ∈
      nonabelianCharacters (SpecialLinearGroup (Fin 2) ℂ × ℤˣ) :=
    ⟨_, ⟨(sl2Upper 1, 1), (sl2Swap, 1), by simpa using hne⟩, rfl⟩
  refine ⟨⟨_, h1⟩, fun h => ?_⟩
  have hsq : ∀ χ : characterSet (SpecialLinearGroup (Fin 2) ℂ × ℤˣ), χ.1 (1, -1) ^ 2 = 4 := by
    rintro ⟨_, ρ, rfl⟩
    have h3 : ρ (1, -1) * ρ (1, -1) = 1 := by
      rw [← map_mul, Prod.mk_mul_mk, one_mul, neg_mul_neg, one_mul]
      exact map_one ρ
    have h4 := congrArg (fun x : SpecialLinearGroup (Fin 2) ℂ => x.1.trace) h3
    have h5 := SpecialLinearGroup.det_coe (ρ (1, -1))
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h4
    rw [Matrix.det_fin_two] at h5
    change (ρ (1, -1)).1.trace ^ 2 = 4
    rw [Matrix.trace_fin_two]
    linear_combination h4 + 2 * h5
  have hA : traceFunction (1, -1) ∈
      characterCoordinateRing (SpecialLinearGroup (Fin 2) ℂ × ℤˣ) := Algebra.subset_adjoin ⟨_, rfl⟩
  have hprime := hasIrreducibleNonabelianPart_iff_isPrime.1 h
  have hmem : (⟨traceFunction (1, -1), hA⟩ - algebraMap ℂ _ 2) *
      (⟨traceFunction (1, -1), hA⟩ + algebraMap ℂ _ 2) ∈
      vanishingIdeal (characterCoordinateRing (SpecialLinearGroup (Fin 2) ℂ × ℤˣ))
        (nonabelianCharacters _) := fun χ _ => by
    change (χ.1 (1, -1) - 2) * (χ.1 (1, -1) + 2) = 0
    linear_combination hsq χ
  rcases hprime.mem_or_mem hmem with h3 | h3
  · have h4 : character (MonoidHom.noncommCoprod _ signHom hcomm) (1, -1) - 2 = 0 := h3 _ h2
    have h5 : (signHom (-1)).1 = (((-1 : ℤˣ) : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [character, MonoidHom.noncommCoprod_apply, map_one, one_mul, h5, Matrix.trace_smul,
      Matrix.trace_one] at h4
    norm_num at h4
  · have h4 : character (MonoidHom.fst (SpecialLinearGroup (Fin 2) ℂ) ℤˣ) (1, -1) + 2 = 0 := h3 _ h1
    rw [character, MonoidHom.coe_fst, SpecialLinearGroup.coe_one, Matrix.trace_one] at h4
    norm_num at h4

end Published3.NonabelianCharactersSanity
