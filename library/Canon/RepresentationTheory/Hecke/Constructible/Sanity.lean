import Canon.RepresentationTheory.Hecke.Constructible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.FinGroupCharZero

noncomputable section

open CategoryTheory MonoidalCategory Module

open scoped Classical

namespace FDRep

variable {G : Type} [Group G]

/-- Schur's lemma on `Irr G`: `dim Hom(E, E') = δ_{E,E'}`.
Catalogue: rt-con-truncated-induction-sanity-helper. -/
theorem finrank_hom_rep_rep (E E' : Irr G) :
    finrank ℂ (E.rep ⟶ E'.rep) = if E = E' then 1 else 0 := by
  have key : Nonempty (E.rep ≅ E'.rep) ↔ E = E' :=
    (Quotient.out_equiv_out (x := E.1) (y := E'.1)).trans Subtype.ext_iff.symm
  rw [FDRep.finrank_hom_simple_simple]
  by_cases h : E = E' <;> simp [h, key]

/-- The element of `K(G)` with coefficients `δ_{E₀,E}` is the basis vector `E₀`.
Catalogue: rt-con-truncated-induction-sanity-helper. -/
theorem finsuppOfFun_ite (E₀ : Irr G) :
    Irr.finsuppOfFun (fun E ↦ if E₀ = E then (1 : ℂ) else 0) = Finsupp.single E₀ 1 := by
  have hf : (Function.support fun E : Irr G ↦ if E₀ = E then (1 : ℂ) else 0).Finite :=
    (Set.finite_singleton E₀).subset fun E hE ↦ by
      by_contra h
      exact hE (if_neg (Ne.symm h))
  rw [Irr.finsuppOfFun, dif_pos hf]
  ext E
  simp [Finsupp.ofSupportFinite_coe, Finsupp.single_apply]

/-- Truncated induction along the identity of `G` with the same `a`-invariants on both sides is the
identity of `K(G)`.
Catalogue: rt-con-truncated-induction-sanity-1. -/
theorem truncatedInduction_id (a : Irr G → ℕ) :
    truncatedInduction (MonoidHom.id G) a a = LinearMap.id := by
  refine Finsupp.lhom_ext fun E'' b ↦ ?_
  have hc : truncatedInductionCoeff (MonoidHom.id G) a a E'' =
      fun E ↦ if E'' = E then (1 : ℂ) else 0 := by
    funext E
    change (if a E = a E'' then (finrank ℂ (E''.rep ⟶ E.rep) : ℂ) else 0) = _
    rw [finrank_hom_rep_rep]
    rcases eq_or_ne E'' E with rfl | h
    · simp
    · simp [h]
  rw [truncatedInduction, Finsupp.linearCombination_single, hc, finsuppOfFun_ite,
    Finsupp.smul_single_one, LinearMap.id_apply]

/-- If no `a`-invariant of `G` equals an `a`-invariant of `K`, truncated induction is zero.
Catalogue: rt-con-truncated-induction-sanity-2. -/
theorem truncatedInduction_eq_zero {K : Type} [Group K] (φ : K →* G) (a : Irr G → ℕ)
    (a' : Irr K → ℕ) (h : ∀ E E'', a E ≠ a' E'') : truncatedInduction φ a a' = 0 := by
  refine Finsupp.lhom_ext fun E'' b ↦ ?_
  have hc : truncatedInductionCoeff φ a a' E'' = 0 := funext fun E ↦ if_neg (h E E'')
  have h0 : Irr.finsuppOfFun (0 : Irr G → ℂ) = 0 := by
    rw [Irr.finsuppOfFun, dif_pos (by simp)]
    ext
    simp [Finsupp.ofSupportFinite_coe]
  rw [truncatedInduction, Finsupp.linearCombination_single, hc, h0, smul_zero,
    LinearMap.zero_apply]

/-- The class in `K(G)` of a simple representation `E` is the basis vector `E`.
Catalogue: rt-con-truncated-induction-sanity-3. -/
theorem classOf_rep (E : Irr G) : classOf E.rep = Finsupp.single E 1 := by
  have hc : (fun E' : Irr G ↦ (finrank ℂ (E'.rep ⟶ E.rep) : ℂ)) =
      fun E' ↦ if E = E' then 1 else 0 := by
    funext E'
    rw [finrank_hom_rep_rep]
    rcases eq_or_ne E' E with rfl | h
    · simp
    · simp [h, Ne.symm h]
  rw [classOf, hc, finsuppOfFun_ite]

/-- The unit representation `ℂ` of `G` has a one-dimensional endomorphism space.
Catalogue: rt-def-lusztig-s-constructible-representations-sanity-helper. -/
theorem finrank_end_unit : finrank ℂ (𝟙_ (FDRep ℂ G) ⟶ 𝟙_ (FDRep ℂ G)) = 1 := by
  have hne : 𝟙 (𝟙_ (FDRep ℂ G)) ≠ 0 := fun h ↦
    one_ne_zero (α := ℂ) (congrArg (fun f : 𝟙_ (FDRep ℂ G) ⟶ _ ↦ f.hom.hom (1 : ℂ)) h)
  refine (finrank_eq_one_iff_of_nonzero' _ hne).2 fun f ↦
    ⟨(by exact f.hom.hom.hom (by exact (1 : ℂ)) : ℂ), ?_⟩
  ext : 3
  change _ * (1 : ℂ) = _
  exact mul_one _

/-- Isomorphic representations have the same class in `K(G)`.
Catalogue: rt-def-lusztig-s-constructible-representations-sanity-helper. -/
theorem classOf_congr {V V' : FDRep ℂ G} (e : V ≅ V') : classOf V = classOf V' := by
  unfold classOf
  congr 1
  funext E
  rw [(Linear.homCongr ℂ (Iso.refl E.rep) e).finrank_eq]

/-- For finite `G` the unit representation is simple, so its class is an element of `Irr G`.
Catalogue: rt-def-lusztig-s-constructible-representations-sanity-helper. -/
theorem exists_irr_iso_unit [Finite G] : ∃ E : Irr G, Nonempty (E.rep ≅ 𝟙_ (FDRep ℂ G)) := by
  have : Simple (𝟙_ (FDRep ℂ G)) :=
    (simple_iff_end_is_rank_one (k := ℂ) _).2 finrank_end_unit
  have e : IsIsomorphic (Quotient.mk (isIsomorphicSetoid _) (𝟙_ (FDRep ℂ G))).out (𝟙_ _) :=
    Quotient.mk_out (s := isIsomorphicSetoid _) _
  exact ⟨⟨_, Simple.of_iso e.some⟩, e⟩

end FDRep

namespace CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A constructible class for `W_I`, with `I` having no proper subset, is the unit representation.
Catalogue: rt-def-equivalence-weight-functions-constructible-representations-sanity-helper. -/
theorem isConstructible_eq_unit (a : (I : Set B) → FDRep.Irr (cs.parabolicSubgroup I) → ℕ)
    {I : Set B} {x : FDRep.GrothendieckSpace (cs.parabolicSubgroup I)}
    (hx : cs.IsConstructible a I x) : (∀ J, ¬ J ⊂ I) → x = FDRep.classOf (𝟙_ _) := by
  induction hx with
  | unit => exact fun _ ↦ rfl
  | induce h _ _ => exact fun hI ↦ absurd h (hI _)
  | sign h _ _ => exact fun hI ↦ absurd h (hI _)

/-- For a Coxeter system of rank `0` (`W = {1}`), `Con(W)` is the unit representation alone.
Catalogue: rt-def-equivalence-weight-functions-constructible-representations-sanity-1. -/
theorem constructibleSet_of_isEmpty [IsEmpty B]
    (a : (I : Set B) → FDRep.Irr (cs.parabolicSubgroup I) → ℕ) :
    cs.constructibleSet a = {FDRep.classOf (𝟙_ _)} := by
  have hS : (Set.univ : Set B) = ∅ := Set.univ_eq_empty_iff.2 ‹_›
  ext x
  refine ⟨fun hx ↦ cs.isConstructible_eq_unit a hx fun J hJ ↦ ?_, fun hx ↦ ?_⟩
  · exact not_subset_of_ssubset hJ fun b _ ↦ isEmptyElim b
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    show cs.IsConstructible a Set.univ _
    rw [hS]
    exact .unit

/-- For `I ≠ ∅`, `j_{W_∅}^{W_I}(unit) ⊗ sgn` is constructible for `W_I` (the source's `sgn ∈ Con`,
once `j_{W_∅}^{W_I}(unit)` is the unit representation).
Catalogue: rt-def-equivalence-weight-functions-constructible-representations-sanity-2. -/
theorem isConstructible_signTwist_unit
    (a : (I : Set B) → FDRep.Irr (cs.parabolicSubgroup I) → ℕ) {I : Set B} (hI : I.Nonempty) :
    cs.IsConstructible a I (cs.signTwist I (FDRep.truncatedInduction
      (cs.parabolicInclusion (Set.empty_subset I)) (a I) (a ∅) (FDRep.classOf (𝟙_ _)))) :=
  .sign (Set.empty_ssubset.2 hI) .unit

/-- For a Coxeter system of rank `0`, any two positive weight functions are equivalent, whatever
the `a`-invariants.
Catalogue: rt-def-equivalence-weight-functions-constructible-representations-sanity-3. -/
theorem constructibleEquiv_of_isEmpty [IsEmpty B]
    (aInv : (W → ℕ) → (I : Set B) → FDRep.Irr (cs.parabolicSubgroup I) → ℕ)
    (L L' : cs.PositiveWeightFunction) : (cs.constructibleEquiv aInv).r L L' := by
  show cs.constructibleSet (aInv L.1) = cs.constructibleSet (aInv L'.1)
  rw [constructibleSet_of_isEmpty, constructibleSet_of_isEmpty]

/-- A simple reflection `s ∈ W_I` acts by `-1` on the sign representation of `W_I`.
Catalogue: rt-def-equivalence-weight-functions-constructible-representations-sanity-4. -/
theorem signRep_simple {I : Set B} {i : B} (hi : i ∈ I) (z : ℂ) :
    (cs.signRep I).ρ ⟨cs.simple i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩ z = -z := by
  have hs : cs.sign (cs.simple i) = -1 := cs.lift_apply_simple _ i
  show (((cs.sign (cs.simple i) : ℤ) : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ) z = -z
  simp [hs]

/-- In rank `0` (`W_S = {1}`) the sign representation of `W_S` is the unit representation.
Catalogue: rt-def-lusztig-s-constructible-representations-sanity-helper. -/
theorem nonempty_signRep_iso_unit_of_isEmpty [IsEmpty B] :
    Nonempty (cs.signRep Set.univ ≅ 𝟙_ (FDRep ℂ (cs.parabolicSubgroup Set.univ))) := by
  refine ⟨Action.mkIso (Iso.refl _) fun g ↦ ?_⟩
  have h1 : ∀ x : W, x ∈ Subgroup.closure (cs.simple '' Set.univ) → x = 1 := fun x hx ↦ by
    rwa [Set.image_univ, Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hx
  obtain rfl : g = 1 := Subtype.ext (h1 g g.2)
  rw [map_one, map_one]
  rfl

/-- Example for §22.1: for finite `W` and `a`-invariants with `a_I(E) = 0` exactly when `E` is the
unit representation of `W_I` (Lusztig's `a_E` for `L > 0`), the unit representation and `sgn` lie
in `Con(W)`: `j_{W_∅}^W(unit) = unit` (the coefficient `dim Hom(1, Res E)` survives only at
`E = unit`), and `j_{W_∅}^W(unit) ⊗ sgn = sgn`.
Catalogue: rt-def-lusztig-s-constructible-representations-sanity-3. -/
theorem unit_mem_constructibleSet_and_signRep_mem [Finite W]
    (a : (I : Set B) → FDRep.Irr (cs.parabolicSubgroup I) → ℕ)
    (ha : ∀ I (E : FDRep.Irr (cs.parabolicSubgroup I)),
      a I E = 0 ↔ FDRep.classOf E.rep = FDRep.classOf (𝟙_ _)) :
    FDRep.classOf (𝟙_ _) ∈ cs.constructibleSet a ∧
      FDRep.classOf (cs.signRep Set.univ) ∈ cs.constructibleSet a := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨i⟩⟩
  · have h1 : FDRep.classOf (𝟙_ (FDRep ℂ (cs.parabolicSubgroup Set.univ))) ∈
        cs.constructibleSet a := by
      show cs.IsConstructible a Set.univ _
      rw [Set.univ_eq_empty_iff.2 hB]
      exact .unit
    exact ⟨h1, by rwa [FDRep.classOf_congr cs.nonempty_signRep_iso_unit_of_isEmpty.some]⟩
  have h : (∅ : Set B) ⊂ Set.univ := Set.empty_ssubset.2 ⟨i, trivial⟩
  obtain ⟨E₀, ⟨e₀⟩⟩ := FDRep.exists_irr_iso_unit (G := cs.parabolicSubgroup ∅)
  obtain ⟨E₁, ⟨e₁⟩⟩ := FDRep.exists_irr_iso_unit (G := cs.parabolicSubgroup Set.univ)
  have hc₀ : FDRep.classOf (𝟙_ (FDRep ℂ (cs.parabolicSubgroup ∅))) = Finsupp.single E₀ 1 := by
    rw [← FDRep.classOf_congr e₀, FDRep.classOf_rep]
  have hc₁ : FDRep.classOf (𝟙_ (FDRep ℂ (cs.parabolicSubgroup Set.univ))) =
      Finsupp.single E₁ 1 := by
    rw [← FDRep.classOf_congr e₁, FDRep.classOf_rep]
  have ha₀ : a ∅ E₀ = 0 := (ha ∅ E₀).2 (FDRep.classOf_congr e₀)
  have ha₁ : ∀ E, a Set.univ E = 0 ↔ E₁ = E := fun E ↦ by
    rw [ha, FDRep.classOf_rep, hc₁, Finsupp.single_left_inj one_ne_zero, eq_comm]
  have hj : FDRep.truncatedInduction (cs.parabolicInclusion h.subset) (a Set.univ) (a ∅)
      (FDRep.classOf (𝟙_ _)) = FDRep.classOf (𝟙_ _) := by
    rw [hc₀, FDRep.truncatedInduction, Finsupp.linearCombination_single, one_smul, hc₁,
      ← FDRep.finsuppOfFun_ite]
    congr 1
    funext E
    rw [FDRep.truncatedInductionCoeff, ha₀]
    by_cases hE : E₁ = E
    · subst hE
      rw [if_pos ((ha₁ _).2 rfl), if_pos rfl,
        (Linear.homCongr ℂ e₀ ((Action.res _ _).mapIso e₁)).finrank_eq]
      exact_mod_cast FDRep.finrank_end_unit
    · rw [if_neg (mt (ha₁ E).1 hE), if_neg hE]
  have hs : cs.signTwist Set.univ (FDRep.classOf (𝟙_ _)) =
      FDRep.classOf (cs.signRep Set.univ) := by
    rw [hc₁, signTwist, Finsupp.linearCombination_single, one_smul]
    exact FDRep.classOf_congr (whiskerRightIso e₁ _ ≪≫ λ_ _)
  have hu := IsConstructible.induce (cs := cs) (a := a) h .unit
  have hsg := IsConstructible.sign (cs := cs) (a := a) h .unit
  rw [hj] at hu hsg
  rw [hs] at hsg
  exact ⟨hu, hsg⟩

/-- Test of §3.1: the length function `ℓ` is a weight function.
Catalogue: rt-def-weight-function-sanity-1. -/
theorem isWeightFunction_length : cs.IsWeightFunction fun w ↦ (cs.length w : ℤ) :=
  fun _ _ h ↦ by simp only [h, Nat.cast_add]

/-- The constant function `1` is not a weight function: additivity at `1 · 1` forces `L(1) = 0`.
Catalogue: rt-def-weight-function-sanity-2. -/
theorem not_isWeightFunction_one : ¬ cs.IsWeightFunction fun _ ↦ (1 : ℤ) := fun h ↦ by
  have := h 1 1 (by rw [mul_one, cs.length_one])
  norm_num at this

end CoxeterSystem

