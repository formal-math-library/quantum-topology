import Canon.Lemmas.Braid.Positive
import Canon.Lemmas.Links3.Coxeter.Matsumoto
import Canon.Published3.Coxeter.ArtinMonoid

/-!
# Tests for the Artin monoid

* The relations of the generators, the universal property, the word length.
* The natural homomorphism to the Artin group and its image.
* The simple elements: the value along every reduced expression (Tits), products with additive
  lengths, and the image in the Coxeter group.
* In type `A_n` the Artin monoid is the monoid of positive braids on `n + 1` strands.
-/

namespace Published3.Coxeter.ArtinMonoidSanity

variable {B : Type*} (M : CoxeterMatrix B)

open ArtinMonoid

/-- The generators satisfy the braid relations. -/
theorem braidRelationsHold_generator : M.BraidRelationsHold (generator M) := by
  intro s t
  have key : ∀ ω : List B, (ω.map (generator M)).prod =
      PresentedMonoid.mk (braidRel M) (FreeMonoid.ofList ω) := by
    intro ω
    induction ω with
    | nil => rfl
    | cons a ω ih =>
      rw [List.map_cons, List.prod_cons, ih, FreeMonoid.ofList_cons, map_mul]
      rfl
  rw [key, key]
  by_cases hst : s = t
  · subst hst; rfl
  by_cases h0 : M s t = 0
  · have h0' : M t s = 0 := (M.symmetric t s).trans h0
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, h0, h0']
    rfl
  · exact PresentedMonoid.mk_eq_mk_of_rel ⟨s, t, hst, h0, rfl, rfl⟩

/-- Two generators with the entry `2` commute. -/
theorem generator_commute {s t : B} (h : M s t = 2) :
    generator M s * generator M t = generator M t * generator M s := by
  have h' : M t s = 2 := (M.symmetric t s).trans h
  have e := braidRelationsHold_generator M s t
  simpa [CoxeterSystem.braidWord, h, h', CoxeterSystem.alternatingWord] using e

/-- Two generators with the entry `3` satisfy the relation of three strands. -/
theorem generator_braid {s t : B} (h : M s t = 3) :
    generator M s * generator M t * generator M s =
      generator M t * generator M s * generator M t := by
  have h' : M t s = 3 := (M.symmetric t s).trans h
  have e := braidRelationsHold_generator M t s
  simpa [CoxeterSystem.braidWord, h, h', CoxeterSystem.alternatingWord, mul_assoc] using e

/-- The universal property: a family of elements of a monoid that satisfies the braid relations is
the family of values of exactly one homomorphism. -/
theorem existsUnique_lift {N : Type*} [Monoid N] {f : B → N} (hf : M.BraidRelationsHold f) :
    ∃! φ : ArtinMonoid M →* N, ∀ s, φ (generator M s) = f s := by
  refine ⟨PresentedMonoid.lift f ?_, fun s => PresentedMonoid.lift_of _ _, ?_⟩
  · rintro _ _ ⟨s, t, -, -, rfl, rfl⟩
    simpa [FreeMonoid.lift_ofList] using hf s t
  · intro ψ hψ
    exact PresentedMonoid.toMonoid.unique _ _ _ hψ

/-- The word length: a homomorphism to the natural numbers whose value at each generator is `1`. -/
theorem exists_length : ∃ φ : ArtinMonoid M →* Multiplicative ℕ,
    ∀ s, φ (generator M s) = Multiplicative.ofAdd 1 :=
  (existsUnique_lift M fun s t => by
    simp [CoxeterSystem.length_alternatingWord, CoxeterSystem.braidWord, M.symmetric t s]).exists

/-- The square of a generator is not the identity, as it is in the Coxeter group. -/
theorem generator_mul_self_ne_one (s : B) : generator M s * generator M s ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_length M
  intro h
  have h' := congrArg φ h
  rw [φ.map_mul, φ.map_one, hφ] at h'
  exact absurd (congrArg Multiplicative.toAdd h') (by decide)

/-- The natural homomorphism sends generators to generators. -/
theorem toArtinGroup_generator (s : B) : toArtinGroup M (generator M s) = M.braidGenerator s :=
  PresentedMonoid.lift_of _ _

/-- The generators generate the Artin monoid. -/
theorem closure_range_generator : Submonoid.closure (Set.range (generator M)) = ⊤ :=
  PresentedMonoid.closure_range_of (braidRel M)

/-- The values of the natural homomorphism are the positive elements of the Artin group, the
products of generators. -/
theorem mrange_toArtinGroup :
    MonoidHom.mrange (toArtinGroup M) = Submonoid.closure (Set.range M.braidGenerator) := by
  rw [MonoidHom.mrange_eq_map, ← closure_range_generator, MonoidHom.map_mclosure, ← Set.range_comp]
  congr 2

/-- The simple element of `w` is the product along every reduced expression of `w`. -/
theorem simpleElement_wordProd {ω : List B} (hω : M.toCoxeterSystem.IsReduced ω) :
    simpleElement M (M.toCoxeterSystem.wordProd ω) = (ω.map (generator M)).prod := by
  have h := (M.toCoxeterSystem.exists_isReduced (M.toCoxeterSystem.wordProd ω)).choose_spec
  exact prod_map_eq_of_isReduced (T := Set.univ) M.toCoxeterSystem
    (fun s _ t _ => braidRelationsHold_generator M s t) h.1 hω (fun _ _ => trivial)
    (fun _ _ => trivial) h.2.symm

/-- The simple element of a simple reflection is the generator. -/
theorem simpleElement_simple (s : B) : simpleElement M (M.simple s) = generator M s := by
  have h : M.toCoxeterSystem.IsReduced [s] := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_singleton, CoxeterSystem.length_simple,
      List.length_singleton]
  simpa [M.toCoxeterSystem_simple] using simpleElement_wordProd M h

/-- Simple elements multiply like the elements of the Coxeter group when the lengths add up. -/
theorem simpleElement_mul {u v : M.Group}
    (h : M.toCoxeterSystem.length (u * v) =
      M.toCoxeterSystem.length u + M.toCoxeterSystem.length v) :
    simpleElement M (u * v) = simpleElement M u * simpleElement M v := by
  obtain ⟨ω, hω, rfl⟩ := M.toCoxeterSystem.exists_isReduced u
  obtain ⟨ω', hω', rfl⟩ := M.toCoxeterSystem.exists_isReduced v
  have hr : M.toCoxeterSystem.IsReduced (ω ++ ω') := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, h, hω.eq, hω'.eq,
      List.length_append]
  rw [← CoxeterSystem.wordProd_append, simpleElement_wordProd M hr, simpleElement_wordProd M hω,
    simpleElement_wordProd M hω', List.map_append, List.prod_append]

/-- The simple element of `w` lifts `w`: its image in the Coxeter group is `w`. -/
theorem toCoxeterGroup_simpleElement (w : M.Group) :
    CoxeterMatrix.BraidGroup.toCoxeterGroup M (toArtinGroup M (simpleElement M w)) = w := by
  have h := (M.toCoxeterSystem.exists_isReduced w).choose_spec
  conv_rhs => rw [h.2]
  rw [simpleElement, CoxeterSystem.wordProd]
  simp [map_list_prod, List.map_map, Function.comp_def, toArtinGroup_generator]

/-- In type `A_n` the Artin monoid is the monoid of positive braids on `n + 1` strands. -/
theorem exists_typeA_equiv (n : ℕ) :
    ∃ e : ArtinMonoid (CoxeterMatrix.A n) ≃* Braid.PositiveBraidMonoid (n + 1),
      ∀ i : Fin n, e (generator _ i) = Braid.PositiveBraidMonoid.σ (n := n + 1) i := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_lift (CoxeterMatrix.A n)
    (f := Braid.PositiveBraidMonoid.σ (n := n + 1))
    ((CoxeterMatrix.braidWord_prod_eq_typeA_iff n _).2
      ⟨fun i j h => Braid.PositiveBraidMonoid.σ_braid h,
        fun i j h => Braid.PositiveBraidMonoid.σ_comm (by omega)⟩)
  obtain ⟨h1, h2⟩ := (CoxeterMatrix.braidWord_prod_eq_typeA_iff n _).1
    (braidRelationsHold_generator (CoxeterMatrix.A n))
  let ψ : Braid.PositiveBraidMonoid (n + 1) →* ArtinMonoid (CoxeterMatrix.A n) :=
    Braid.PositiveBraidMonoid.lift (n := n + 1) (generator (CoxeterMatrix.A n))
      (fun i j h => h2 i j (by omega)) fun i j h => h1 i j h
  have hψ : ∀ i : Fin n, ψ (Braid.PositiveBraidMonoid.σ (n := n + 1) i) = generator _ i :=
    fun i => Braid.PositiveBraidMonoid.lift_σ (n := n + 1) _ _ _ i
  refine ⟨φ.toMulEquiv ψ ?_ ?_, hφ⟩
  · refine MonoidHom.eq_of_eqOn_denseM (closure_range_generator _) ?_
    rintro _ ⟨i, rfl⟩
    simp [hφ, hψ]
  · refine MonoidHom.eq_of_eqOn_denseM (PresentedMonoid.closure_range_of _) ?_
    rintro _ ⟨i, rfl⟩
    change φ (ψ (Braid.PositiveBraidMonoid.σ (n := n + 1) i)) = _
    rw [hψ, hφ]
    rfl

end Published3.Coxeter.ArtinMonoidSanity
