import Canon.Lemmas.Torsion.SignChange
import Canon.Lemmas.Torsion.Unique
import Canon.Published2.BasedComplex.TorsionChoice
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Tests for the data of the sign-refined torsion

Auxiliary choices: they exist for every finite-dimensional complex; the chosen vectors, the cycles
and the boundaries form bases of the chain spaces; every choice gives the torsion; the number of
chosen vectors is the rank of the differential, so that a choice with too few vectors fails.
For the complex `ℚ --3--> ℚ³ --2--> ℚ` a choice is written down.

Sign exponent: it is the parity of the exponent in the library's sign-refined torsion, so that this
torsion is `(-1) ^ N(C)` times the torsion; it vanishes for acyclic complexes; it is `1` for the
complex `ℚ --3--> ℚ³ --2--> ℚ` of length `2`, and `0` if the length is taken to be `3`.
-/

namespace Published2.BasedComplexSanity

open CategoryTheory Published2.BasedComplex

universe u v

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {n k : ℕ → ℕ}
  {h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)}

section Choices

/-- Every complex of finite-dimensional spaces with based homology has auxiliary choices. -/
theorem nonempty_torsionChoice [∀ i, Module.Finite F (C.X i)] : Nonempty (TorsionChoice C h) := by
  obtain ⟨r, b, z, hs⟩ := Torsion.exists_isSplitting C h
  exact ⟨⟨r, b, z, hs⟩⟩

/-- In degree `0` there is nothing to choose, and in degree `i + 1` as many vectors are chosen as
the rank of `∂ : C_{i+1} → C_i`. -/
theorem rank_eq (t : TorsionChoice C h) :
    t.rank 0 = 0 ∧
      ∀ i, t.rank (i + 1) = Module.finrank F (LinearMap.range (C.d (i + 1) i).hom) :=
  ⟨t.isSplitting.1, t.isSplitting.r_succ⟩

/-- The boundaries of the chosen vectors form a basis of the image of the differential. -/
theorem boundaries_basis (t : TorsionChoice C h) (i : ℕ) :
    LinearIndependent F (fun j => (C.d (i + 1) i).hom (t.lift (i + 1) j)) ∧
      Submodule.span F (Set.range fun j => (C.d (i + 1) i).hom (t.lift (i + 1) j)) =
        LinearMap.range (C.d (i + 1) i).hom := by
  refine ⟨t.isSplitting.linearIndependent_d i, le_antisymm ?_ (t.isSplitting.range_d_le i)⟩
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact ⟨_, rfl⟩

/-- The classes of the chosen cycles are the vectors of the given basis of the homology. -/
theorem class_cycle (t : TorsionChoice C h) (i : ℕ) (j : Fin (k i)) :
    (C.homologyπ i).hom (t.cycle i j) = h i j :=
  t.isSplitting.2.2.2 i j

/-- The boundaries of the vectors chosen in degree `i + 1`, the cycles and the vectors chosen in
degree `i` form a basis of `C_i`. -/
theorem exists_basis (t : TorsionChoice C h) (i : ℕ) :
    ∃ B : Module.Basis (Fin (t.rank (i + 1) + k i + t.rank i)) F (C.X i),
      (∀ j, B (Fin.castAdd _ (Fin.castAdd _ j)) = (C.d (i + 1) i).hom (t.lift (i + 1) j)) ∧
      (∀ j, B (Fin.castAdd _ (Fin.natAdd _ j)) = (C.iCycles i).hom (t.cycle i j)) ∧
      ∀ j, B (Fin.natAdd _ j) = t.lift i j := by
  refine ⟨t.isSplitting.basis i, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
    rw [t.isSplitting.coe_basis]
  · exact Torsion.juxtaposed_boundary C _ _ i j
  · exact Torsion.juxtaposed_cycle C _ _ i j
  · exact Torsion.juxtaposed_chain C _ _ i j

/-- Every choice gives the torsion, as the alternating product of the determinants of the bases
above. -/
theorem torsion_eq (t : TorsionChoice C h) (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ)
    (hm : ∀ i, m < i → n i = 0) :
    Torsion.torsion C c h = Torsion.torsionOf C c t.lift t.cycle m :=
  Torsion.torsion_eq_torsionOf t.isSplitting c m hm

/-- A choice without vectors in degree `i + 1` exists only if the differential `C_{i+1} → C_i`
vanishes. -/
theorem rank_eq_zero_iff [∀ i, Module.Finite F (C.X i)] (t : TorsionChoice C h) (i : ℕ) :
    t.rank (i + 1) = 0 ↔ C.d (i + 1) i = 0 := by
  rw [(rank_eq t).2 i, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact ⟨fun h0 => ModuleCat.hom_ext h0, fun h0 => by rw [h0]; rfl⟩

/-- **Example.** In the complex `ℚ --3--> ℚ³ --2--> ℚ`, whose middle space has the basis
`w₀, w₁, w₂` with `∂ u = 3 w₀` and `∂ w₂ = 2 v`, and whose homology is spanned by the class of
`w₁`, one may choose the vector `w₂` in degree `1` and the vector `u` in degree `2`. -/
theorem exists_torsionChoice_example :
    ∃ (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (k : ℕ → ℕ)
      (h : ∀ i, Module.Basis (Fin (k i)) ℚ (C.homology i)) (v : C.X 0) (w : Fin 3 → C.X 1)
      (u : C.X 2) (t : TorsionChoice C h),
      (C.d 2 1).hom u = (3 : ℚ) • w 0 ∧ (C.d 1 0).hom (w 2) = (2 : ℚ) • v ∧ v ≠ 0 ∧
      LinearIndependent ℚ w ∧
      (∀ i, t.rank i = if i = 1 ∨ i = 2 then 1 else 0) ∧
      (∀ j, t.lift 1 j = w 2) ∧ (∀ j, t.lift 2 j = u) ∧
      k 1 = 1 ∧ ∀ j, (C.iCycles 1).hom (t.cycle 1 j) = w 1 := by
  have h1 : ∀ j : Fin (Torsion.Split.exRank 1), j = ⟨0, by decide⟩ := fun j =>
    Fin.ext (Nat.lt_one_iff.1 (show (j : ℕ) < 1 from j.isLt))
  have h2 : ∀ j : Fin (Torsion.Split.exRank 2), j = ⟨0, by decide⟩ := fun j =>
    Fin.ext (Nat.lt_one_iff.1 (show (j : ℕ) < 1 from j.isLt))
  have h3 : ∀ j : Fin (Torsion.Split.exBetti 1), j = ⟨0, by decide⟩ := fun j =>
    Fin.ext (Nat.lt_one_iff.1 (show (j : ℕ) < 1 from j.isLt))
  let r := Torsion.Split.exRank
  let b := Torsion.Split.exBetti
  let s := Torsion.Split.exScalar
  let C := Torsion.Split.complex r b s
  have hs := Torsion.Split.exScalar_ne_zero
  refine ⟨C, b, Torsion.Split.homologyBasis r b s rfl hs,
    Torsion.Split.chainBasis r b s 0 ⟨0, by decide⟩, Torsion.Split.chainBasis r b s 1,
    Torsion.Split.chainBasis r b s 2 ⟨0, by decide⟩,
    ⟨r, Torsion.Split.b r b s, Torsion.Split.z r b s, rfl,
      Torsion.Split.linearIndependent_d_b r b s hs, Torsion.Split.range_d_le_span_d_b r b s hs,
      Torsion.Split.homologyπ_z r b s rfl hs⟩,
    Torsion.Split.d_b r b s 1 ⟨0, by decide⟩, Torsion.Split.d_b r b s 0 ⟨0, by decide⟩,
    (Torsion.Split.chainBasis r b s 0).ne_zero _,
    (Torsion.Split.chainBasis r b s 1).linearIndependent, fun _ => rfl, fun j => ?_, fun j => ?_,
    rfl, fun j => ?_⟩
  · rw [h1 j]; rfl
  · rw [h2 j]; rfl
  · rw [h3 j]; exact Torsion.Split.iCycles_z r b s 1 _

end Choices

section SignExponent

/-- For a based complex with based homology, `N(C)` is the parity of the exponent in the library's
sign-refined torsion, which is read off the numbers of vectors of the bases. -/
theorem signExponent_eq (m : ℕ) (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) :
    signExponent m C = (Torsion.signRefinedTorsion.exponent m n k : ZMod 2) := by
  have hn : ∀ i, Module.finrank F (C.X i) = n i := fun i => by
    rw [Module.finrank_eq_card_basis (c i), Fintype.card_fin]
  have hk : ∀ i, Module.finrank F (C.homology i) = k i := fun i => by
    rw [Module.finrank_eq_card_basis (h i), Fintype.card_fin]
  simp [signExponent, Torsion.signRefinedTorsion.exponent, hn, hk]

/-- The sign-refined torsion of a complex of length `m` is `(-1) ^ N(C)` times the torsion. -/
theorem signRefinedTorsion_eq (m : ℕ) (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (hm : ∀ i, m < i → n i = 0) :
    Torsion.signRefinedTorsion m C c h =
      (if signExponent m C = 0 then 1 else -1) * Torsion.torsion C c h := by
  rw [Torsion.signRefinedTorsion_eq_neg_one_pow_mul m C c h hm, signExponent_eq m c h]
  congr 1
  by_cases he : Even (Torsion.signRefinedTorsion.exponent m n k)
  · rw [he.neg_one_pow, if_pos ((ZMod.natCast_eq_zero_iff_even).2 he)]
  · rw [(Nat.not_even_iff_odd.1 he).neg_one_pow, if_neg fun h0 => he
      ((ZMod.natCast_eq_zero_iff_even).1 h0)]

/-- The sign exponent of an acyclic complex is `0`. -/
theorem signExponent_acyclic (m : ℕ) (hC : C.Acyclic) : signExponent m C = 0 := by
  have h0 : ∀ i, Module.finrank F (C.homology i) = 0 := fun i => by
    have := Torsion.subsingleton_homology_of_acyclic C hC i
    exact Module.finrank_zero_of_subsingleton
  simp [signExponent, h0]

/-- **Example.** The line `ℚ` in degree `0` has the sign exponent `1 · 1 = 1` as a complex of length
`0`, and `1 · 1 + 1 · 1 = 0` as a complex of length `1`. -/
theorem signExponent_line :
    signExponent 0 ((ChainComplex.single₀ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)) = 1 ∧
      signExponent 1 ((ChainComplex.single₀ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)) = 0 := by
  have e0 : Module.finrank ℚ
      (((ChainComplex.single₀ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).homology 0) = 1 := by
    rw [(HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0
      (ModuleCat.of ℚ ℚ)).toLinearEquiv.finrank_eq]
    exact Module.finrank_self ℚ
  have c0 : Module.finrank ℚ
      (((ChainComplex.single₀ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).X 0) = 1 :=
    Module.finrank_self ℚ
  have c1 : Module.finrank ℚ
      (((ChainComplex.single₀ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).X 1) = 0 := by
    have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (ModuleCat.of ℚ ℚ) 1
        (by simp))
    exact Module.finrank_zero_of_subsingleton
  have e1 : Module.finrank ℚ
      (((ChainComplex.single₀ (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).homology 1) = 0 := by
    have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0 (ModuleCat.of ℚ ℚ) 1
        (by simp))
    exact Module.finrank_zero_of_subsingleton
  simp only [signExponent, Finset.sum_range_succ, Finset.sum_range_zero, e0, c0, c1, e1]
  decide

/-- **Example.** For every complex with chain spaces of the dimensions `1, 3, 1` and homology of
the dimensions `0, 1, 0`, such as `ℚ --3--> ℚ³ --2--> ℚ`, the sign exponent is `1` for the length
`2` and `0` for the length `3`. -/
theorem signExponent_example
    (hn : ∀ i, Module.finrank F (C.X i) =
      if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0)
    (hk : ∀ i, Module.finrank F (C.homology i) = if i = 1 then 1 else 0) :
    signExponent 2 C = 1 ∧ signExponent 3 C = 0 := by
  simp only [signExponent, hn, hk]
  decide

/-- There is such a complex. -/
theorem exists_signExponent_example :
    ∃ C : ChainComplex (ModuleCat.{0} ℚ) ℕ, signExponent 2 C = 1 ∧ signExponent 3 C = 0 := by
  refine ⟨Torsion.Split.complex Torsion.Split.exRank Torsion.Split.exBetti Torsion.Split.exScalar,
    signExponent_example (fun i => ?_) fun i => ?_⟩
  · rw [Module.finrank_eq_card_basis (Torsion.Split.chainBasis _ _ _ i), Fintype.card_fin,
      Torsion.Split.ex_card]
  · rw [Module.finrank_eq_card_basis (Torsion.Split.homologyBasis _ _ _ Torsion.Split.exRank_zero
      Torsion.Split.exScalar_ne_zero i), Fintype.card_fin, Torsion.Split.exBetti_eq]

end SignExponent

end Published2.BasedComplexSanity
