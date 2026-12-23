import Canon.RepresentationTheory.FiniteDimensional.Indecomposable
import Canon.RepresentationTheory.FiniteDimensional.Indecomposable.Widening.ExampleTwoSummands
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.Algebra.Module.Projective

universe v u

open CategoryTheory Limits Quiver

namespace IndecomposableSanity

/-- Every simple (irreducible) module is indecomposable.
Catalogue: qt-def-indecomposable-module. -/
theorem isIndecomposable_of_isSimpleModule (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module R M] [IsSimpleModule R M] : Module.IsIndecomposable R M := by
  refine ⟨IsSimpleModule.nontrivial R M, fun N₁ N₂ h => ?_⟩
  rcases eq_bot_or_eq_top N₁ with h₁ | h₁
  · exact Or.inl h₁
  · exact Or.inr (eq_bot_of_top_isCompl (h₁ ▸ h))

/-- The zero module is not indecomposable.
Catalogue: qt-def-indecomposable-module. -/
theorem not_isIndecomposable_punit (R : Type u) [Ring R] :
    ¬ Module.IsIndecomposable R PUnit.{v + 1} :=
  fun h => not_nontrivial PUnit h.1

/-- `k ⊕ k` is not indecomposable: it is the internal direct sum of its two coordinate lines.
Catalogue: qt-def-indecomposable-module. -/
theorem not_isIndecomposable_prod (k : Type u) [Field k] :
    ¬ Module.IsIndecomposable k (k × k) := by
  rintro ⟨-, h⟩
  rcases h _ _ LinearMap.isCompl_range_inl_inr with h₁ | h₁
  · have := LinearMap.mem_range_self (LinearMap.inl k k k) 1
    rw [h₁, Submodule.mem_bot] at this
    simpa using congrArg Prod.fst this
  · have := LinearMap.mem_range_self (LinearMap.inr k k k) 1
    rw [h₁, Submodule.mem_bot] at this
    simpa using congrArg Prod.snd this

/-- `ℤ` is an indecomposable `ℤ`-module that is not simple: two nonzero ideals of `ℤ` meet in
the product of nonzero elements.
Catalogue: qt-def-indecomposable-module. -/
theorem isIndecomposable_int : Module.IsIndecomposable ℤ ℤ := by
  refine ⟨inferInstance, fun I J h => ?_⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨x, hxI, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.1
  obtain ⟨y, hyJ, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.2
  have hI : x * y ∈ I := by rw [mul_comm, ← smul_eq_mul]; exact I.smul_mem y hxI
  have hJ : x * y ∈ J := by rw [← smul_eq_mul]; exact J.smul_mem x hyJ
  exact mul_ne_zero hx hy (Submodule.disjoint_def.1 h.disjoint _ hI hJ)

/-- The submodule form agrees with Mathlib's categorical `Indecomposable` in `ModuleCat R`:
`M` is nonzero and every biproduct splitting `M ≅ Y ⊞ Z` has a zero factor.
Catalogue: qt-def-indecomposable-module. -/
theorem isIndecomposable_iff_indecomposable (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module R M] :
    Module.IsIndecomposable R M ↔ Indecomposable (ModuleCat.of R M) := by
  refine ⟨fun ⟨hnt, hdec⟩ => ⟨fun hz => ?_, fun Y Z e => ?_⟩,
    fun h => ⟨?_, fun p q hpq => ?_⟩⟩
  · exact not_subsingleton M (ModuleCat.isZero_of_iff_subsingleton.mp hz)
  · let f : M ≃ₗ[R] Y × Z := (e ≪≫ ModuleCat.biprodIsoProd Y Z).toLinearEquiv
    let o := Submodule.orderIsoMapComap f.symm
    have hc := o.isCompl_iff.1 (LinearMap.isCompl_range_inl_inr (R := R) (M := Y) (M₂ := Z))
    rcases hdec _ _ hc with h | h
    · left
      have h0 : LinearMap.inl R Y Z = 0 :=
        LinearMap.range_eq_bot.mp (o.injective (h.trans o.map_bot.symm))
      have := subsingleton_of_forall_eq (0 : Y) fun y => by
        simpa using congrArg Prod.fst (LinearMap.congr_fun h0 y)
      exact ModuleCat.isZero_of_subsingleton _
    · right
      have h0 : LinearMap.inr R Y Z = 0 :=
        LinearMap.range_eq_bot.mp (o.injective (h.trans o.map_bot.symm))
      have := subsingleton_of_forall_eq (0 : Z) fun z => by
        simpa using congrArg Prod.snd (LinearMap.congr_fun h0 z)
      exact ModuleCat.isZero_of_subsingleton _
  · rw [← not_subsingleton_iff_nontrivial]
    exact fun hs => h.1 (ModuleCat.isZero_of_subsingleton _)
  · let e : ModuleCat.of R M ≅ ModuleCat.of R p ⊞ ModuleCat.of R q :=
      (Submodule.prodEquivOfIsCompl p q hpq).symm.toModuleIso ≪≫
        (ModuleCat.biprodIsoProd (ModuleCat.of R p) (ModuleCat.of R q)).symm
    rcases h.2 _ _ e with h | h
    · exact Or.inl (Submodule.subsingleton_iff_eq_bot.mp
        (ModuleCat.isZero_of_iff_subsingleton.mp h))
    · exact Or.inr (Submodule.subsingleton_iff_eq_bot.mp
        (ModuleCat.isZero_of_iff_subsingleton.mp h))

/-- The printed external form: `M` is indecomposable iff `M` is nonzero and, for all `R`-modules
`V`, `W` in the universe of `M` (no loss: a summand of `M` is isomorphic to a submodule of `M`;
the cross-universe form is not proved here), an isomorphism `M ≅ V ⊕ W` forces `V = 0` or `W = 0`.
Catalogue: qt-def-indecomposable-module. -/
theorem isIndecomposable_iff_forall_linearEquiv_prod (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module R M] :
    Module.IsIndecomposable R M ↔ Nontrivial M ∧
      ∀ (V W : Type v) [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W],
        (M ≃ₗ[R] V × W) → Subsingleton V ∨ Subsingleton W := by
  refine ⟨fun ⟨hnt, hdec⟩ => ⟨hnt, fun V W _ _ _ _ f => ?_⟩,
    fun ⟨hnt, h⟩ => ⟨hnt, fun p q hpq => ?_⟩⟩
  · let o := Submodule.orderIsoMapComap f.symm
    have hc := o.isCompl_iff.1 (LinearMap.isCompl_range_inl_inr (R := R) (M := V) (M₂ := W))
    rcases hdec _ _ hc with h | h
    · left
      have h0 : LinearMap.inl R V W = 0 :=
        LinearMap.range_eq_bot.mp (o.injective (h.trans o.map_bot.symm))
      exact subsingleton_of_forall_eq (0 : V) fun v => by
        simpa using congrArg Prod.fst (LinearMap.congr_fun h0 v)
    · right
      have h0 : LinearMap.inr R V W = 0 :=
        LinearMap.range_eq_bot.mp (o.injective (h.trans o.map_bot.symm))
      exact subsingleton_of_forall_eq (0 : W) fun w => by
        simpa using congrArg Prod.snd (LinearMap.congr_fun h0 w)
  · rcases h p q (Submodule.prodEquivOfIsCompl p q hpq).symm with h | h
    · exact Or.inl (Submodule.subsingleton_iff_eq_bot.mp h)
    · exact Or.inr (Submodule.subsingleton_iff_eq_bot.mp h)

/-- At the edge of the printed sentence: the zero module satisfies the printed splitting clause
(`0 ≅ V ⊕ W` forces `V = 0` or `W = 0`), yet it is not indecomposable: `0` is excluded, as in the
count of Webb's Theorem 6.1.2, against the literal defining sentence.
Catalogue: qt-def-indecomposable-module. -/
theorem punit_printed_splitting_and_not_isIndecomposable (R : Type u) [Ring R] :
    (∀ (V W : Type v) [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W],
        (PUnit.{v + 1} ≃ₗ[R] V × W) → Subsingleton V ∨ Subsingleton W) ∧
      ¬ Module.IsIndecomposable R PUnit.{v + 1} := by
  refine ⟨fun V W _ _ _ _ f => Or.inl ⟨fun x y => ?_⟩, fun h => not_nontrivial PUnit h.1⟩
  have hx : (x, (0 : W)) = (y, 0) := f.symm.injective (Subsingleton.elim _ _)
  exact congrArg Prod.fst hx

/-- `ℤ` is a principal indecomposable module of `ℤ`: the regular module is indecomposable.
Catalogue: qt-def-principal-indecomposable-module. -/
theorem isPrincipalIndecomposable_int : Module.IsPrincipalIndecomposable ℤ ℤ := by
  have htop : Module.IsIndecomposable ℤ (⊤ : Submodule ℤ ℤ) := by
    obtain ⟨hN, h⟩ := isIndecomposable_int
    refine ⟨@Equiv.nontrivial _ _ Submodule.topEquiv.toEquiv hN, fun N₁ N₂ hc => ?_⟩
    let f := Submodule.orderIsoMapComap (Submodule.topEquiv : (⊤ : Submodule ℤ ℤ) ≃ₗ[ℤ] ℤ)
    rcases h (f N₁) (f N₂) (f.isCompl hc) with h₁ | h₁
    · exact Or.inl (f.injective (h₁.trans f.map_bot.symm))
    · exact Or.inr (f.injective (h₁.trans f.map_bot.symm))
  refine ⟨1, fun _ => ⊤, ?_, fun _ => htop, 0, ⟨Submodule.topEquiv.symm⟩⟩
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_subsingleton _)
    iSup_const

/-- `ℤ/2` is not a principal indecomposable `ℤ`-module, though it is simple (so indecomposable):
summands of the regular module `ℤ` have no `2`-torsion.
Catalogue: qt-def-principal-indecomposable-module. -/
theorem not_isPrincipalIndecomposable_zmod_two :
    ¬ Module.IsPrincipalIndecomposable ℤ (ZMod 2) := by
  rintro ⟨n, P, -, -, i, ⟨e⟩⟩
  have h : (2 : ℤ) • e 1 = 0 := by
    rw [← map_zsmul, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, map_zero]
  have h1 : ((e 1 : P i) : ℤ) = 0 := by simpa using congrArg (fun z : P i => (z : ℤ)) h
  exact (by decide : (1 : ZMod 2) ≠ 0) (e.map_eq_zero_iff.1 (Submodule.coe_eq_zero.1 h1))

/-- The zero module is not a principal indecomposable module.
Catalogue: qt-def-principal-indecomposable-module. -/
theorem not_isPrincipalIndecomposable_punit (R : Type u) [Ring R] :
    ¬ Module.IsPrincipalIndecomposable R PUnit.{v + 1} := by
  rintro ⟨n, P, -, hP, i, ⟨e⟩⟩
  exact not_nontrivial PUnit (@Equiv.nontrivial _ _ e.toEquiv (hP i).1)

/-- The arrow `X : a ⟶ b` of the Kronecker quiver. -/
abbrev X : KroneckerQuiver.a ⟶ KroneckerQuiver.b := KroneckerQuiver.Arrow.X

/-- The arrow `Y : a ⟶ b` of the Kronecker quiver. -/
abbrev Y : KroneckerQuiver.a ⟶ KroneckerQuiver.b := KroneckerQuiver.Arrow.Y

/-- The Kronecker quiver has exactly two arrows `a ⟶ b`, and they are distinct.
Catalogue: qt-def-representation-of-a-quiver. -/
theorem kronecker_arrows :
    (∀ x : KroneckerQuiver.a ⟶ KroneckerQuiver.b, x = X ∨ x = Y) ∧ X ≠ Y := by
  refine ⟨fun x => ?_, fun h => ?_⟩
  · cases x <;> simp
  · cases h

/-- The Kronecker quiver has no arrow `b ⟶ a` and no loops.
Catalogue: qt-def-representation-of-a-quiver. -/
theorem kronecker_no_other_arrows :
    IsEmpty (KroneckerQuiver.b ⟶ KroneckerQuiver.a) ∧
      IsEmpty (KroneckerQuiver.a ⟶ KroneckerQuiver.a) ∧
      IsEmpty (KroneckerQuiver.b ⟶ KroneckerQuiver.b) :=
  ⟨⟨fun x => by cases x⟩, ⟨fun x => by cases x⟩, ⟨fun x => by cases x⟩⟩

/-- The two arrows of a representation act by independent, arbitrary (not necessarily
injective) linear maps: the Kronecker representation `ℚ ⇉ ℚ` with `ρ(X) = id`, `ρ(Y) = 0`.
Catalogue: qt-def-representation-of-a-quiver. -/
theorem exists_kroneckerRepresentation :
    ∃ ρ : Quiver.Representation ℚ KroneckerQuiver, ρ.obj KroneckerQuiver.a = ModuleCat.of ℚ ℚ ∧
      (ρ.map X).hom ≠ (ρ.map Y).hom ∧ (ρ.map Y).hom = 0 := by
  refine ⟨⟨fun _ => ModuleCat.of ℚ ℚ, fun {_ _} x => match x with
    | KroneckerQuiver.Arrow.X => 𝟙 _
    | KroneckerQuiver.Arrow.Y => 0⟩, rfl, fun h => ?_, ModuleCat.hom_zero⟩
  have := LinearMap.congr_fun h 1
  simp [ModuleCat.hom_id] at this

/-- A quiver with no vertices has exactly one representation.
Catalogue: qt-def-representation-of-a-quiver. -/
theorem representation_eq_of_isEmpty (Q : Type) [Quiver.{0} Q] [IsEmpty Q]
    (ρ σ : Quiver.Representation.{v} ℚ Q) : ρ = σ :=
  Prefunctor.ext (fun x => isEmptyElim x) (fun x => isEmptyElim x)

/-- The vertex idempotents and arrows of the Kronecker quiver as `2 × 2` matrices, i.e. as
endomorphisms of `V_a ⊕ V_b = ℚ ⊕ ℚ` for the representation `ρ(X) = 1`, `ρ(Y) = 0`. -/
def kroneckerMatrixGen : PathAlgebra.Gen KroneckerQuiver → Matrix (Fin 2) (Fin 2) ℚ
  | .inl .a => !![1, 0; 0, 0]
  | .inl .b => !![0, 0; 0, 1]
  | .inr ⟨.a, .b, KroneckerQuiver.Arrow.X⟩ => !![0, 0; 1, 0]
  | .inr ⟨.a, .b, KroneckerQuiver.Arrow.Y⟩ => 0

/-- In the path algebra of the Kronecker quiver the arrows `X ≠ Y` (the relations do not
collapse it): `X ↦ E₁₀`, `Y ↦ 0` respects the relations in `M₂(ℚ)`.
Catalogue: qt-def-representation-of-a-quiver. -/
theorem pathAlgebra_arrow_ne : PathAlgebra.arrow ℚ X ≠ PathAlgebra.arrow ℚ Y := by
  intro h
  let φ := RingQuot.liftAlgHom (s := PathAlgebra.Rel ℚ KroneckerQuiver) ℚ
    ⟨FreeAlgebra.lift ℚ kroneckerMatrixGen,
      fun x y (hxy : PathAlgebra.Rel ℚ KroneckerQuiver x y) => by
    cases hxy with
    | idem i j =>
      cases i <;> cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
        simp [kroneckerMatrixGen, Matrix.mul_apply, Fin.sum_univ_two]
    | sum =>
      rw [show (Finset.univ : Finset KroneckerQuiver) = {.a, .b} from rfl,
        Finset.sum_pair (by decide)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [kroneckerMatrixGen]
    | target x =>
      cases x <;> ext r c <;> fin_cases r <;> fin_cases c <;>
        simp [kroneckerMatrixGen, Matrix.mul_apply, Fin.sum_univ_two]
    | source x =>
      cases x <;> ext r c <;> fin_cases r <;> fin_cases c <;>
        simp [kroneckerMatrixGen, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have := congrArg φ h
  simp only [PathAlgebra.arrow, φ, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    kroneckerMatrixGen] at this
  simpa using congrFun (congrFun this 1) 0

/-- An arrow `x : a ⟶ b` lies in `e_b (kQ) e_a`: `e_b X e_a = X` (left `kQ`-modules are covariant
representations).
Catalogue: qt-def-representation-of-a-quiver. -/
theorem pathAlgebra_vertex_mul_arrow_mul_vertex :
    PathAlgebra.vertex ℚ KroneckerQuiver.b * PathAlgebra.arrow ℚ X *
      PathAlgebra.vertex ℚ KroneckerQuiver.a = PathAlgebra.arrow ℚ X := by
  have h1 : PathAlgebra.vertex ℚ KroneckerQuiver.b * PathAlgebra.arrow ℚ X =
      PathAlgebra.arrow ℚ X := by
    simp only [PathAlgebra.vertex, PathAlgebra.arrow, ← map_mul]
    exact RingQuot.mkAlgHom_rel ℚ (PathAlgebra.Rel.target X)
  have h2 : PathAlgebra.arrow ℚ X * PathAlgebra.vertex ℚ KroneckerQuiver.a =
      PathAlgebra.arrow ℚ X := by
    simp only [PathAlgebra.vertex, PathAlgebra.arrow, ← map_mul]
    exact RingQuot.mkAlgHom_rel ℚ (PathAlgebra.Rel.source X)
  rw [h1, h2]

/-- Non-composable paths multiply to zero: `X · Y = 0` (`Y` ends at `b`, `X` starts at `a`).
Catalogue: qt-def-representation-of-a-quiver. -/
theorem pathAlgebra_arrow_mul_arrow : PathAlgebra.arrow ℚ X * PathAlgebra.arrow ℚ Y = 0 := by
  have h1 : PathAlgebra.arrow ℚ X * PathAlgebra.vertex ℚ KroneckerQuiver.a =
      PathAlgebra.arrow ℚ X := by
    simp only [PathAlgebra.vertex, PathAlgebra.arrow, ← map_mul]
    exact RingQuot.mkAlgHom_rel ℚ (PathAlgebra.Rel.source X)
  have h2 : PathAlgebra.vertex ℚ KroneckerQuiver.b * PathAlgebra.arrow ℚ Y =
      PathAlgebra.arrow ℚ Y := by
    simp only [PathAlgebra.vertex, PathAlgebra.arrow, ← map_mul]
    exact RingQuot.mkAlgHom_rel ℚ (PathAlgebra.Rel.target Y)
  have h3 : PathAlgebra.vertex ℚ KroneckerQuiver.a * PathAlgebra.vertex ℚ KroneckerQuiver.b =
      (0 : PathAlgebra ℚ KroneckerQuiver) := by
    simp only [PathAlgebra.vertex, ← map_mul]
    rw [RingQuot.mkAlgHom_rel ℚ (PathAlgebra.Rel.idem _ _)]
    simp
  rw [← h1, ← h2, mul_assoc, ← mul_assoc (PathAlgebra.vertex ℚ _), h3, zero_mul, mul_zero]

/-- The standard labels for `n = 4` and `n = 5` are `0 ≤ p ≤ ⌊n/2⌋`: `2` is one for both, `3`
and `-1` are not for `n = 5`.
Catalogue: qt-not-convention-out-of-range-standard-irreducible-principal-indec. -/
theorem standardLabels_four_five :
    (2 : ℤ) ∈ TemperleyLieb.standardLabels 4 ∧ (2 : ℤ) ∈ TemperleyLieb.standardLabels 5 ∧
      (3 : ℤ) ∉ TemperleyLieb.standardLabels 5 ∧ (-1 : ℤ) ∉ TemperleyLieb.standardLabels 5 := by
  norm_num [TemperleyLieb.standardLabels]

/-- At `β = 0`, `n = 2`, the label `p = 1 = n/2` carries no irreducible (`L_{2,1} = 0`); at
`β = 1` it does.
Catalogue: qt-not-convention-out-of-range-standard-irreducible-principal-indec. -/
theorem simpleLabels_two :
    (1 : ℤ) ∉ TemperleyLieb.simpleLabels (0 : ℚ) 2 ∧
      (1 : ℤ) ∈ TemperleyLieb.simpleLabels (1 : ℚ) 2 := by
  norm_num [TemperleyLieb.simpleLabels, TemperleyLieb.standardLabels]

/-- Degenerate case `n = 0`, `β = 0`: the label `0` is kept (`V_{0,0}` has Gram form `1`).
Catalogue: qt-not-convention-out-of-range-standard-irreducible-principal-indec. -/
theorem zero_mem_simpleLabels_zero : (0 : ℤ) ∈ TemperleyLieb.simpleLabels (0 : ℚ) 0 := by
  norm_num [TemperleyLieb.simpleLabels, TemperleyLieb.standardLabels]

/-- Out of range, the extended family is the zero module: `V_{n,-1} = V_{n,n+1} = 0`.
Catalogue: qt-not-convention-out-of-range-standard-irreducible-principal-indec. -/
theorem isZero_extendByZero_out_of_range {R : Type u} [CommRing R] {δ : R} {n : ℕ}
    (V : TemperleyLieb.standardLabels n → ModuleCat.{v} (TemperleyLieb R δ n)) :
    IsZero (TemperleyLieb.extendByZero _ V (-1)) ∧
      IsZero (TemperleyLieb.extendByZero _ V (n + 1)) := by
  have h₁ : (-1 : ℤ) ∉ TemperleyLieb.standardLabels n := by
    simp [TemperleyLieb.standardLabels]
  have h₂ : ((n : ℤ) + 1) ∉ TemperleyLieb.standardLabels n := by
    intro h
    have h' : 0 ≤ (n : ℤ) + 1 ∧ 2 * ((n : ℤ) + 1) ≤ n := h
    omega
  simp only [TemperleyLieb.extendByZero, dif_neg h₁, dif_neg h₂]
  exact ⟨ModuleCat.isZero_of_subsingleton _, ModuleCat.isZero_of_subsingleton _⟩

/-- In range, the extended family is the given module.
Catalogue: qt-not-convention-out-of-range-standard-irreducible-principal-indec. -/
theorem extendByZero_of_mem {R : Type u} [CommRing R] {δ : R} {n : ℕ} (S : Set ℤ)
    (V : S → ModuleCat.{v} (TemperleyLieb R δ n)) {p : ℤ} (hp : p ∈ S) :
    TemperleyLieb.extendByZero S V p = V ⟨p, hp⟩ := by
  simp only [TemperleyLieb.extendByZero, dif_pos hp]

end IndecomposableSanity

namespace IndecomposableSanity

/-- The submodules of the regular module of `M₂(ℚ)` (the ring acting on itself by left
multiplication) are its left ideals: the matrices whose second column is zero form a submodule,
the matrices whose second row is zero do not (`E₂₁ · E₁₁ = E₂₁`).
Catalogue: qt-def-regular-representation-2. -/
theorem regular_module_matrix_submodules :
    (∃ N : Submodule (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
        (N : Set (Matrix (Fin 2) (Fin 2) ℚ)) = {x | x 0 1 = 0 ∧ x 1 1 = 0}) ∧
      ¬ ∃ N : Submodule (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
        (N : Set (Matrix (Fin 2) (Fin 2) ℚ)) = {x | x 1 0 = 0 ∧ x 1 1 = 0} := by
  refine ⟨⟨{ carrier := {x : Matrix (Fin 2) (Fin 2) ℚ | x 0 1 = 0 ∧ x 1 1 = 0},
             add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, rfl⟩, ?_⟩
  · rintro x y ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩
    simp [hx₁, hx₂, hy₁, hy₂]
  · simp
  · rintro a x ⟨hx₁, hx₂⟩
    simp [smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hx₁, hx₂]
  · rintro ⟨N, hN⟩
    have hmem : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ∈ N := by
      rw [← SetLike.mem_coe, hN]
      simp
    have h := N.smul_mem (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) hmem
    rw [← SetLike.mem_coe, hN] at h
    simp [smul_eq_mul] at h

/-- The endomorphisms of the regular module of `M₂(ℚ)` are right multiplications: `x ↦ x · E₁₂`
is linear for the left regular action, while `x ↦ E₁₂ · x` is not (it does not commute with the
action of `E₂₁` at `1`: `E₁₂ E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ E₁₂`).
Catalogue: qt-def-regular-representation-2. -/
theorem regular_module_matrix_linearMaps :
    (∃ f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[Matrix (Fin 2) (Fin 2) ℚ] Matrix (Fin 2) (Fin 2) ℚ,
        ∀ x, f x = x * !![0, 1; 0, 0]) ∧
      ¬ ∃ f : Matrix (Fin 2) (Fin 2) ℚ →ₗ[Matrix (Fin 2) (Fin 2) ℚ] Matrix (Fin 2) (Fin 2) ℚ,
        ∀ x, f x = !![0, 1; 0, 0] * x := by
  refine ⟨⟨{ toFun := fun x => x * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ),
             map_add' := fun x y => add_mul x y _,
             map_smul' := fun a x => by simp [smul_eq_mul, mul_assoc] }, fun x => rfl⟩, ?_⟩
  rintro ⟨f, hf⟩
  have h := map_smul f (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 1
  rw [hf, hf, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  have h₀₀ := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀₀

end IndecomposableSanity

namespace IndecomposableSanity

universe w

/-- Indecomposability passes along a linear equivalence. -/
theorem isIndecomposable_of_linearEquiv {R : Type u} {M : Type v} {M' : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M')
    (h : Module.IsIndecomposable R M) : Module.IsIndecomposable R M' := by
  obtain ⟨hnt, hdec⟩ := h
  refine ⟨e.symm.toEquiv.nontrivial, fun N₁ N₂ hc => ?_⟩
  let f := Submodule.orderIsoMapComap e.symm
  rcases hdec (f N₁) (f N₂) (f.isCompl hc) with h₁ | h₁
  · exact Or.inl (f.injective (h₁.trans f.map_bot.symm))
  · exact Or.inr (f.injective (h₁.trans f.map_bot.symm))

/-- A principal indecomposable module is indecomposable. -/
theorem isIndecomposable_of_isPrincipalIndecomposable {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : Module.IsPrincipalIndecomposable R M) :
    Module.IsIndecomposable R M := by
  obtain ⟨n, P, -, hP, i, ⟨e⟩⟩ := h
  exact isIndecomposable_of_linearEquiv e.symm (hP i)

/-- A principal indecomposable module is projective: it is a direct summand of the regular
module. -/
theorem projective_of_isPrincipalIndecomposable {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (h : Module.IsPrincipalIndecomposable R M) :
    Module.Projective R M := by
  classical
  obtain ⟨n, P, hint, -, i, ⟨e⟩⟩ := h
  let φ : (DirectSum (Fin n) fun j => P j) ≃ₗ[R] R :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hint
  have hsum : Module.Projective R (DirectSum (Fin n) fun j => P j) :=
    Module.Projective.of_equiv φ.symm
  have hPi : Module.Projective R (P i) :=
    Module.Projective.of_split (DirectSum.lof R (Fin n) (fun j => P j) i)
      (DirectSum.component R (Fin n) (fun j => P j) i)
      (by ext x; simp)
  exact Module.Projective.of_equiv e.symm

/-- A module isomorphic to a principal indecomposable module is one. -/
theorem isPrincipalIndecomposable_of_linearEquiv {R : Type u} {M : Type v} {M' : Type w}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M')
    (h : Module.IsPrincipalIndecomposable R M) : Module.IsPrincipalIndecomposable R M' := by
  obtain ⟨n, P, hint, hP, i, ⟨f⟩⟩ := h
  exact ⟨n, P, hint, hP, i, ⟨e.symm.trans f⟩⟩

/-- When the regular module is indecomposable it is its own (only) principal indecomposable
module. -/
theorem isPrincipalIndecomposable_self {R : Type u} [Ring R] (h : Module.IsIndecomposable R R) :
    Module.IsPrincipalIndecomposable R R := by
  refine ⟨1, fun _ => ⊤, ?_, fun _ => isIndecomposable_of_linearEquiv Submodule.topEquiv.symm h,
    0, ⟨Submodule.topEquiv.symm⟩⟩
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_subsingleton _)
    iSup_const

/-- The two coordinate ideals `k × 0` and `0 × k` of the product algebra `k × k`, as submodules
of its regular module. -/
def coordinateIdeal (k : Type u) [Field k] : Fin 2 → Submodule (k × k) (k × k) :=
  ![Ideal.prod ⊤ ⊥, Ideal.prod ⊥ ⊤]

/-- The two coordinate ideals of `k × k` are complementary: the regular module of `k × k` is
their internal direct sum. -/
theorem isCompl_coordinateIdeal (k : Type u) [Field k] :
    IsCompl (coordinateIdeal k 0) (coordinateIdeal k 1) := by
  refine ⟨Submodule.disjoint_def.2 fun x h₀ h₁ => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · have h₀' : x ∈ Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k) := h₀
    have h₁' : x ∈ Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k) := h₁
    rw [Ideal.mem_prod] at h₀' h₁'
    exact Prod.ext (by simpa using h₁'.1) (by simpa using h₀'.2)
  · have hx : x = (x.1, 0) + (0, x.2) := by simp
    rw [hx]
    refine Submodule.add_mem_sup ?_ ?_
    · change (x.1, (0 : k)) ∈ Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k)
      simp [Ideal.mem_prod]
    · change ((0 : k), x.2) ∈ Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k)
      simp [Ideal.mem_prod]

/-- The regular module of `k × k` is the internal direct sum of its two coordinate ideals. -/
theorem isInternal_coordinateIdeal (k : Type u) [Field k] :
    DirectSum.IsInternal (coordinateIdeal k) :=
  (DirectSum.isInternal_submodule_iff_isCompl (coordinateIdeal k) (i := 0) (j := 1) (by decide)
    (by ext i; fin_cases i <;> simp)).2 (isCompl_coordinateIdeal k)

/-- Each coordinate ideal of `k × k` is an indecomposable module: any nonzero element generates
it. -/
theorem isIndecomposable_coordinateIdeal (k : Type u) [Field k] (i : Fin 2) :
    Module.IsIndecomposable (k × k) (coordinateIdeal k i) := by
  have : IsSimpleModule (k × k) (coordinateIdeal k i) := by
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    fin_cases i
    · refine ⟨⟨⟨⟨(1, 0), by simp [coordinateIdeal, Ideal.mem_prod]⟩, 0, by simp [Subtype.ext_iff]⟩⟩, ?_⟩
      rintro ⟨⟨a, b⟩, hm⟩ hne ⟨⟨c, d⟩, hy⟩
      have hm' : (a, b) ∈ Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k) := hm
      have hy' : (c, d) ∈ Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k) := hy
      simp only [Ideal.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and] at hm' hy'
      subst hm' hy'
      have ha : a ≠ 0 := fun h => hne (by simp [Subtype.ext_iff, h])
      refine ⟨(c / a, 0), Subtype.ext ?_⟩
      simp [LinearMap.toSpanSingleton_apply, div_mul_cancel₀ _ ha]
    · refine ⟨⟨⟨⟨(0, 1), by simp [coordinateIdeal, Ideal.mem_prod]⟩, 0, by simp [Subtype.ext_iff]⟩⟩, ?_⟩
      rintro ⟨⟨a, b⟩, hm⟩ hne ⟨⟨c, d⟩, hy⟩
      have hm' : (a, b) ∈ Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k) := hm
      have hy' : (c, d) ∈ Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k) := hy
      simp only [Ideal.mem_prod, Submodule.mem_top, Submodule.mem_bot, and_true] at hm' hy'
      subst hm' hy'
      have hb : b ≠ 0 := fun h => hne (by simp [Subtype.ext_iff, h])
      refine ⟨(0, d / b), Subtype.ext ?_⟩
      simp [LinearMap.toSpanSingleton_apply, div_mul_cancel₀ _ hb]
  exact isIndecomposable_of_isSimpleModule _ _

/-- The principal indecomposable modules of the product algebra `k × k` over a field: each of the
two coordinate ideals is one, from the decomposition `k × k = (k × 0) ⊕ (0 × k)`. -/
theorem isPrincipalIndecomposable_coordinateIdeal (k : Type u) [Field k] (i : Fin 2) :
    Module.IsPrincipalIndecomposable (k × k) (coordinateIdeal k i) :=
  ⟨2, coordinateIdeal k, isInternal_coordinateIdeal k, isIndecomposable_coordinateIdeal k,
    i, ⟨LinearEquiv.refl _ _⟩⟩

/-- The regular module of `k × k` is not a principal indecomposable module: it splits into its
two coordinate ideals, so it is a direct sum of two of them. -/
theorem not_isPrincipalIndecomposable_prod_self (k : Type u) [Field k] :
    ¬ Module.IsPrincipalIndecomposable (k × k) (k × k) := by
  rintro ⟨n, P, -, hP, i, ⟨e⟩⟩
  obtain ⟨-, hdec⟩ := isIndecomposable_of_linearEquiv e.symm (hP i)
  have h1 : ((1 : k), (0 : k)) ∈ coordinateIdeal k 0 := by
    change ((1 : k), (0 : k)) ∈ Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k)
    simp [Ideal.mem_prod]
  have h2 : ((0 : k), (1 : k)) ∈ coordinateIdeal k 1 := by
    change ((0 : k), (1 : k)) ∈ Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k)
    simp [Ideal.mem_prod]
  rcases hdec _ _ (isCompl_coordinateIdeal k) with h | h
  · rw [h, Submodule.mem_bot] at h1
    simpa using congrArg Prod.fst h1
  · rw [h, Submodule.mem_bot] at h2
    simpa using congrArg Prod.snd h2

section UpperTriangular

open PrincipalIndecomposableExample

/-- A non-semisimple example: for the algebra of upper triangular `2 × 2` complex matrices, the
two column ideals are principal indecomposable modules, coming from the decomposition of the
regular module into columns. -/
theorem isPrincipalIndecomposable_upperTriangular_columns :
    Module.IsPrincipalIndecomposable upperTriangular firstColumn ∧
      Module.IsPrincipalIndecomposable upperTriangular secondColumn :=
  ⟨isPrincipalIndecomposable_firstColumn, isPrincipalIndecomposable_secondColumn⟩

/-- The second column of the upper triangular matrices is a principal indecomposable module that
is not simple: the line spanned by the corner matrix unit is a proper nonzero submodule. So
principal indecomposable modules are not the simple modules. -/
theorem secondColumn_isPrincipalIndecomposable_not_simple :
    Module.IsPrincipalIndecomposable upperTriangular secondColumn ∧
      ∃ N : Submodule upperTriangular secondColumn, N ≠ ⊥ ∧ N ≠ ⊤ :=
  ⟨isPrincipalIndecomposable_secondColumn, cornerLine, cornerLine_ne_bot_ne_top⟩

/-- The regular module of the upper triangular matrices is the direct sum of its two columns, so
it is neither indecomposable nor principal indecomposable. -/
theorem not_isPrincipalIndecomposable_upperTriangular_self :
    ¬ Module.IsIndecomposable upperTriangular upperTriangular ∧
      ¬ Module.IsPrincipalIndecomposable upperTriangular upperTriangular :=
  not_isPrincipalIndecomposable_upperTriangular

end UpperTriangular

end IndecomposableSanity
