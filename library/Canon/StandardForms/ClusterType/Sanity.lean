import Canon.Cluster.MutationFinite
import Canon.Cluster.SemifieldClusterComplex
import Canon.Cluster.SemifieldSeed.Sanity
import Canon.Lemmas.Cluster.FiniteType.CartanBridge
import Canon.Lemmas.Cluster.FiniteType.Counterpart
import Canon.Lemmas.Cluster.FiniteType.MakeSource
import Canon.Lemmas.Cluster.FiniteType.SeedEvaluation
import Canon.Lemmas.Cluster.FiniteType.SourceOrbit
import Canon.Lemmas.Cluster.SemifieldSeed.MutationSystem
import Canon.Lemmas.Cluster.SemifieldSeed.Transport
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixClassification
import Canon.StandardForms.ClusterType

/-!
# Tests of strong isomorphisms, series and Cartan–Killing types
-/

namespace StandardForms.ClusterTypeTest

open Cluster Matrix StandardForms.ClusterType
open ClusterAlgebra (CoefficientSemifield TropicalSemifield AmbientField)

attribute [local instance] CoefficientSemifield.isDomain_groupRing

universe u

section Strong

variable {P : Type*} [CoefficientSemifield P] {F F' F'' : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] [Field F'] [Algebra (MonoidAlgebra ℤ P) F'] [Field F'']
  [Algebra (MonoidAlgebra ℤ P) F''] {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] {S₀ : SemifieldSeed P F ι}
  {S₀' : SemifieldSeed P F' ι'} {S₀'' : SemifieldSeed P F'' ι''}

/-- Strongly isomorphic algebras have seeds that correspond. -/
theorem exists_transports (h : IsStronglyIsomorphic S₀ S₀') :
    ∃ (φ : F ≃ₐ[MonoidAlgebra ℤ P] F') (T : SemifieldSeed P F' ι') (e : ι ≃ ι'),
      S₀'.Reachable T ∧ SemifieldSeed.Transports φ.toAlgHom e S₀ T := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨T, hT, e, hx, hy, hB⟩ := h S₀ (.refl S₀)
  exact ⟨φ, T, e.symm, hT, fun i => by simp [hx], fun i => by simp [hy],
    by simp [hB, Matrix.reindex_apply]⟩

/-- It suffices that one seed goes to a seed of the other algebra, as in the source. -/
theorem of_transports {φ : F ≃ₐ[MonoidAlgebra ℤ P] F'} {T : SemifieldSeed P F' ι'} {e : ι ≃ ι'}
    (hT : S₀'.Reachable T) (h : SemifieldSeed.Transports φ.toAlgHom e S₀ T) :
    IsStronglyIsomorphic S₀ S₀' := by
  refine ⟨φ, fun S hS => ?_⟩
  obtain ⟨U, hU, hSU⟩ := h.exists_reachable hS
  refine ⟨U, hT.trans hU, e.symm, ?_, ?_, ?_⟩
  · funext i
    have := hSU.x_eq (e.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  · funext i
    have := hSU.y_eq (e.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  · rw [← hSU.B_eq, Matrix.reindex_apply]

/-- Some seed suffices. -/
theorem iff_some_seed : IsStronglyIsomorphic S₀ S₀' ↔
    ∃ (φ : F ≃ₐ[MonoidAlgebra ℤ P] F') (T : SemifieldSeed P F' ι') (e : ι ≃ ι'),
      S₀'.Reachable T ∧ SemifieldSeed.Transports φ.toAlgHom e S₀ T :=
  ⟨exists_transports, fun ⟨_, _, _, hT, h⟩ => of_transports hT h⟩

/-- Strong isomorphism is reflexive. -/
theorem strong_refl (S : SemifieldSeed P F ι) : IsStronglyIsomorphic S S :=
  ⟨AlgEquiv.refl, fun T hT => ⟨T, hT, Equiv.refl ι, rfl, rfl, by simp⟩⟩

/-- Strong isomorphism is symmetric. -/
theorem strong_symm (h : IsStronglyIsomorphic S₀ S₀') : IsStronglyIsomorphic S₀' S₀ := by
  obtain ⟨φ, T, e, hT, h⟩ := exists_transports h
  obtain ⟨U, hU, hUS⟩ := h.exists_reachable' hT.symm
  refine of_transports (φ := φ.symm) (e := e.symm) hU ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have := hUS.x_eq (e.symm i)
    rw [Equiv.apply_symm_apply] at this
    simp [← this]
  · have := hUS.y_eq (e.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  · rw [← hUS.B_eq]
    ext i j
    simp

/-- Strong isomorphism is transitive. -/
theorem strong_trans (h : IsStronglyIsomorphic S₀ S₀') (h' : IsStronglyIsomorphic S₀' S₀'') :
    IsStronglyIsomorphic S₀ S₀'' := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := h'
  refine ⟨φ.trans ψ, fun S hS => ?_⟩
  obtain ⟨T, hT, e, hx, hy, hB⟩ := h S hS
  obtain ⟨U, hU, f, hx', hy', hB'⟩ := h' T hT
  exact ⟨U, hU, f.trans e, by funext i; simp [hx', hx], by funext i; simp [hy', hy],
    by ext i j; simp [hB', hB]⟩

/-- A seed and every seed reached from it give strongly isomorphic algebras. -/
theorem strong_of_reachable {S T : SemifieldSeed P F ι} (h : S.Reachable T) :
    IsStronglyIsomorphic S T :=
  ⟨AlgEquiv.refl, fun U hU => ⟨U, h.symm.trans hU, Equiv.refl ι, rfl, rfl, by simp⟩⟩

/-- A seed and a renumbering of it give strongly isomorphic algebras. -/
theorem strong_of_isRelabellingOf {S T : SemifieldSeed P F ι} (h : T.IsRelabellingOf S) :
    IsStronglyIsomorphic S T := by
  obtain ⟨σ, hx, hy, hB⟩ := h
  exact of_transports (φ := AlgEquiv.refl) (e := σ.symm) (.refl T)
    ⟨fun i => by simp [hx], fun i => by simp [hy], by simp [hB, Matrix.reindex_apply]⟩

/-- A strong isomorphism induces an isomorphism of the cluster algebras. -/
theorem strong_clusterAlgebra (h : IsStronglyIsomorphic S₀ S₀') :
    ∃ φ : F ≃ₐ[MonoidAlgebra ℤ P] F', φ '' S₀.clusterVariables = S₀'.clusterVariables ∧
      S₀.clusterAlgebra.map φ.toAlgHom = S₀'.clusterAlgebra := by
  obtain ⟨φ, T, e, hT, h⟩ := exists_transports h
  have himage : φ.toAlgHom '' S₀.clusterVariables = S₀'.clusterVariables := by
    rw [h.image_clusterVariables, hT.clusterVariables_eq]
  refine ⟨φ, himage, ?_⟩
  rw [SemifieldSeed.clusterAlgebra, SemifieldSeed.clusterAlgebra, ← Algebra.adjoin_image, himage]

/-- Strongly isomorphic algebras have the same rank. -/
theorem strong_card (h : IsStronglyIsomorphic S₀ S₀') : Fintype.card ι = Fintype.card ι' := by
  obtain ⟨_, _, e, _⟩ := exists_transports h
  exact Fintype.card_congr e

/-- Strongly isomorphic algebras are both of finite type or neither. -/
theorem strong_isFiniteType (h : IsStronglyIsomorphic S₀ S₀') (hS : S₀.IsFiniteType) :
    S₀'.IsFiniteType := by
  obtain ⟨φ, hφ, -⟩ := strong_clusterAlgebra h
  have := hS.image φ
  rwa [hφ] at this

/-- Seeds reached from a seed with zero exchange matrix have zero exchange matrix. -/
theorem B_eq_zero_of_reachable {P F ι : Type*} [CoefficientSemifield P] [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] [Fintype ι] [DecidableEq ι] {S T : SemifieldSeed P F ι}
    (h : S.Reachable T) (hS : S.B = 0) : T.B = 0 := by
  induction h with
  | refl => exact hS
  | tail _ hst ih =>
    obtain ⟨k, rfl⟩ := hst
    ext i j
    simp [SemifieldSeed.mutate, matrixMutation, ih]

/-- Every seed of the second algebra is the image of one of the first, up to renumbering: the
seeds correspond. -/
theorem strong_surjective (h : IsStronglyIsomorphic S₀ S₀') {T : SemifieldSeed P F' ι'}
    (hT : S₀'.Reachable T) : ∃ (φ : F ≃ₐ[MonoidAlgebra ℤ P] F') (S : SemifieldSeed P F ι)
      (e : ι ≃ ι'), S₀.Reachable S ∧ SemifieldSeed.Transports φ.toAlgHom e S T := by
  obtain ⟨φ, U, e, hU, h⟩ := exists_transports h
  obtain ⟨S, hS, hST⟩ := h.exists_reachable' (hU.symm.trans hT)
  exact ⟨φ, S, e, hS, hST⟩

/-- The exchange matrix matters: an algebra whose initial matrix is zero is strongly isomorphic
only to algebras whose initial matrix is zero. -/
theorem strong_B_zero {P F F' ι ι' : Type*} [CoefficientSemifield P] [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] [Field F'] [Algebra (MonoidAlgebra ℤ P) F'] [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : SemifieldSeed P F ι}
    {S' : SemifieldSeed P F' ι'} (h : IsStronglyIsomorphic S S') (hS : S.B = 0) : S'.B = 0 := by
  obtain ⟨_, T, e, hT, h⟩ := exists_transports h
  refine B_eq_zero_of_reachable hT.symm ?_
  rw [← h.B_eq, hS]
  ext i j
  simp

end Strong

/-- The semifield with one element, in every universe. -/
abbrev One : Type u := TropicalSemifield PEmpty.{u + 1}

/-- Seeds with every exchange matrix and coefficient tuple exist. -/
theorem exists_seed (P : Type u) [CoefficientSemifield P] {n : ℕ} (y : Fin n → P)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSkewSymmetrizable) :
    ∃ S : SemifieldSeed P (AmbientField P (Fin n)) (Fin n), S.B = B ∧ S.y = y :=
  ⟨Cluster.SemifieldSeedTest.initialSeed y B hB, rfl, rfl⟩

/-- The zero matrix is skew-symmetrizable. -/
theorem isSkewSymmetrizable_zero (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℤ).IsSkewSymmetrizable :=
  ⟨fun _ => 1, fun _ => one_pos, fun i j => by simp⟩

/-- In rank one coefficients matter: `y = 1` and `y` a generator give algebras that are not
strongly isomorphic. -/
theorem exists_not_strong_coefficients :
    ∃ (S S' : SemifieldSeed (Tropical ℤ) (AmbientField (Tropical ℤ) (Fin 1)) (Fin 1)),
      S.B = S'.B ∧ ¬ IsStronglyIsomorphic S S' := by
  obtain ⟨S, hB, hy⟩ := exists_seed (Tropical ℤ) (fun _ : Fin 1 => Tropical.trop (1 : ℤ))
    (isSkewSymmetrizable_zero 1)
  obtain ⟨S', hB', hy'⟩ := exists_seed (Tropical ℤ) (fun _ : Fin 1 => (1 : Tropical ℤ))
    (isSkewSymmetrizable_zero 1)
  refine ⟨S, S', hB.trans hB'.symm, fun h => ?_⟩
  obtain ⟨_, T, e, hT, h⟩ := exists_transports h
  have h1 : T.y 0 = Tropical.trop (1 : ℤ) := by
    rw [Subsingleton.elim (0 : Fin 1) (e 0), ← h.y_eq, hy]
  rcases (Cluster.SemifieldSeedTest.reachable_iff_rank_one S' T).1 hT with rfl | rfl
  · rw [hy'] at h1
    exact absurd (congrArg Tropical.untrop h1) (by decide)
  · rw [SemifieldSeed.mutate_y_self, hy', inv_one] at h1
    exact absurd (congrArg Tropical.untrop h1) (by decide)

/-- The exchange matrix of type `A₂`. -/
abbrev typeATwo : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- The exchange matrix of the Kronecker quiver. -/
abbrev kronecker : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -2, 0]

/-- The two examples are skew-symmetrizable. -/
theorem isSkewSymmetrizable_examples :
    typeATwo.IsSkewSymmetrizable ∧ kronecker.IsSkewSymmetrizable :=
  ⟨⟨fun _ => 1, fun _ => one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩,
    ⟨fun _ => 1, fun _ => one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩⟩

/-- A series has a member exactly when its matrix is skew-symmetrizable. -/
theorem exists_member_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    B.IsSkewSymmetrizable ↔ ∃ (P : Type u) (_ : CoefficientSemifield P) (F : Type u) (_ : Field F)
      (_ : Algebra (MonoidAlgebra ℤ P) F) (S : SemifieldSeed P F (Fin n)), S.B = B := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨S, hS, -⟩ := exists_seed (One.{u}) (fun _ => 1) h
    exact ⟨One.{u}, inferInstance, _, inferInstance, inferInstance, S, hS⟩
  · rintro ⟨P, _, F, _, _, S, rfl⟩
    exact S.skewSymmetrizable

/-- A series of finite type has a skew-symmetrizable matrix. -/
theorem finite_skew {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (h : IsFiniteTypeSeries.{u} B) :
    B.IsSkewSymmetrizable := by
  obtain ⟨P, _, F, _, _, S, rfl, -⟩ := h
  exact S.skewSymmetrizable

/-- A matrix with Cartan companion of finite type gives a series of finite type. -/
theorem finite_of_companion {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSkewSymmetrizable)
    (h : B.cartanCounterpart.IsFiniteTypeCartan) : IsFiniteTypeSeries.{u} B := by
  obtain ⟨P, _, F, _, _, S, rfl⟩ := (exists_member_iff.{u} B).1 hB
  exact ⟨P, ‹_›, F, ‹_›, ‹_›, S, rfl,
    SemifieldSeed.finite_clusterVariables_of_finite_reachable
      (SemifieldSeed.finite_setOf_reachable S h)⟩

/-- The series of types `A₁ × A₁` and `A₂` are of finite type. -/
theorem finite_examples :
    IsFiniteTypeSeries.{u} (0 : Matrix (Fin 2) (Fin 2) ℤ) ∧ IsFiniteTypeSeries.{u} typeATwo := by
  refine ⟨finite_of_companion (isSkewSymmetrizable_zero 2) ?_,
    finite_of_companion isSkewSymmetrizable_examples.1 ?_⟩ <;>
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
      first
      | decide
      | (intro i j; fin_cases i <;> fin_cases j <;> decide)

/-- In a series of finite type some mutation of the matrix has a companion of finite type. -/
theorem exists_companion {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (h : IsFiniteTypeSeries.{u} B) :
    ∃ M ∈ mutationClass B, M.cartanCounterpart.IsFiniteTypeCartan := by
  obtain ⟨P, _, F, _, _, S₀, rfl, hfin⟩ := h
  obtain ⟨d, hd, hskew⟩ := S₀.skewSymmetrizable
  have hB : FiniteType.Symmetrizes d S₀.B := ⟨hd, hskew⟩
  have hher := FiniteType.hereditary_of_finiteRealOrbits hB
    (SemifieldSeed.finiteRealOrbits_of_reachable hfin (SemifieldSeed.Reachable.refl S₀))
  obtain ⟨B', hr, -, hdom⟩ := FiniteType.exists_reach_acyclic_dominant hB hher
  obtain ⟨ks, hks⟩ := hr.exists_list
  exact ⟨B', hr,
    (hks ▸ hB.mutateList ks : FiniteType.Symmetrizes d B').isFiniteTypeCartan_of_dominant hdom⟩

/-- The mutation class of the Kronecker matrix has two elements. -/
theorem mutationClass_kronecker {M : Matrix (Fin 2) (Fin 2) ℤ} (h : M ∈ mutationClass kronecker) :
    M = kronecker ∨ M = -kronecker := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hst ih =>
    obtain ⟨k, rfl⟩ := hst
    rcases ih with rfl | rfl
    · refine .inr ?_
      fin_cases k <;> decide
    · refine .inl ?_
      fin_cases k <;> decide

/-- The series of the Kronecker matrix is not of finite type. -/
theorem not_finite_kronecker :
    ¬ IsFiniteTypeSeries.{u} (!![0, 2; -2, 0] : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h
  obtain ⟨M, hM, hA, hdet⟩ := exists_companion h
  have h' := hdet Finset.univ
  let e : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 := Equiv.subtypeUnivEquiv Finset.mem_univ
  change 0 < (M.cartanCounterpart.submatrix e e).det at h'
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fin_two] at h'
  rcases mutationClass_kronecker hM with rfl | rfl <;> simp [Matrix.cartanCounterpart] at h'

/-- A matrix that is not skew-symmetrizable has no series of finite type. -/
theorem not_finite_not_skew : ¬ IsFiniteTypeSeries.{u} (!![1] : Matrix (Fin 1) (Fin 1) ℤ) := by
  intro h
  obtain ⟨d, hd, hB⟩ := finite_skew h
  have := hB 0 0
  simp at this
  linarith [hd 0]

section Series

variable {n n' n'' : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {B' : Matrix (Fin n') (Fin n') ℤ}
  {B'' : Matrix (Fin n'') (Fin n'') ℤ}

/-- Strong isomorphism of series is reflexive. -/
theorem series_refl (P : Type u) [CoefficientSemifield P] (hB : B.IsSkewSymmetrizable) :
    IsStronglyIsomorphicSeries P B B :=
  ⟨hB, hB, fun F _ _ S hS => ⟨F, ‹_›, ‹_›, S, hS, strong_refl S⟩,
    fun F _ _ S hS => ⟨F, ‹_›, ‹_›, S, hS, strong_refl S⟩⟩

/-- Strong isomorphism of series is symmetric. -/
theorem series_symm {P : Type u} [CoefficientSemifield P]
    (h : IsStronglyIsomorphicSeries P B B') : IsStronglyIsomorphicSeries P B' B :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Strong isomorphism of series is transitive. -/
theorem series_trans {P : Type u} [CoefficientSemifield P]
    (h : IsStronglyIsomorphicSeries P B B') (h' : IsStronglyIsomorphicSeries P B' B'') :
    IsStronglyIsomorphicSeries P B B'' := by
  refine ⟨h.1, h'.2.1, fun F _ _ S hS => ?_, fun F _ _ S hS => ?_⟩
  · obtain ⟨F', _, _, S', hS', hi⟩ := h.2.2.1 F S hS
    obtain ⟨F'', _, _, S'', hS'', hi'⟩ := h'.2.2.1 F' S' hS'
    exact ⟨F'', ‹_›, ‹_›, S'', hS'', strong_trans hi hi'⟩
  · obtain ⟨F', _, _, S', hS', hi⟩ := h'.2.2.2 F S hS
    obtain ⟨F'', _, _, S'', hS'', hi'⟩ := h.2.2.2 F' S' hS'
    exact ⟨F'', ‹_›, ‹_›, S'', hS'', strong_trans hi hi'⟩

/-- A mutation class followed by a renumbering gives a strongly isomorphic series, member by
member. -/
theorem member_of_reach {N : Matrix (Fin n) (Fin n) ℤ} (hN : N ∈ mutationClass B)
    (e : Fin n ≃ Fin n') (he : Matrix.reindex e e N = B') (P : Type u) [CoefficientSemifield P]
    (F : Type u) [Field F] [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F (Fin n))
    (hS : S.B = B) : ∃ S' : SemifieldSeed P F (Fin n'), S'.B = B' ∧ IsStronglyIsomorphic S S' := by
  subst hS
  obtain ⟨U, hU, rfl⟩ := SemifieldSeed.exists_reachable_B hN
  obtain ⟨d, hd, hB⟩ := U.skewSymmetrizable
  let V : SemifieldSeed P F (Fin n') :=
    { x := U.x ∘ e.symm
      y := U.y ∘ e.symm
      B := B'
      algebraicIndependent := U.algebraicIndependent.comp _ e.symm.injective
      generates := by rw [e.symm.surjective.range_comp]; exact U.generates
      skewSymmetrizable :=
        ⟨d ∘ e.symm, fun i => hd _, fun i j => by subst he; simpa using hB (e.symm i) (e.symm j)⟩ }
  refine ⟨V, rfl, strong_trans (strong_of_reachable hU) ?_⟩
  exact of_transports (φ := AlgEquiv.refl) (e := e) (.refl V)
    ⟨fun i => by simp [V], fun i => by simp [V], he⟩

/-- The source's description: two series are strongly isomorphic exactly when mutations and a
renumbering carry one matrix to the other. -/
theorem series_iff_mutation (P : Type u) [CoefficientSemifield P] (hB : B.IsSkewSymmetrizable)
    (hB' : B'.IsSkewSymmetrizable) :
    IsStronglyIsomorphicSeries P B B' ↔
      ∃ N ∈ mutationClass B, ∃ e : Fin n ≃ Fin n', Matrix.reindex e e N = B' := by
  constructor
  · intro h
    obtain ⟨S', hS', -⟩ := exists_seed P (fun _ => 1) hB'
    obtain ⟨F₀, _, _, S, hS, hi⟩ := h.2.2.2 _ S' hS'
    obtain ⟨_, T, e, hT, hT'⟩ := exists_transports hi
    subst hS hS'
    refine ⟨T.B, hT.reach_B, e.symm, ?_⟩
    rw [← hT'.B_eq]
    ext i j
    simp
  · rintro ⟨N, hN, e, he⟩
    refine ⟨hB, hB', fun F _ _ S hS => ⟨F, ‹_›, ‹_›, member_of_reach hN e he P F S hS⟩,
      fun F _ _ S hS => ⟨F, ‹_›, ‹_›, ?_⟩⟩
    have hr : Quiv.Reach B N := hN
    obtain ⟨N', hN', he'⟩ : ∃ N' ∈ mutationClass B', Matrix.reindex e.symm e.symm N' = B := by
      have key : ∀ {X : Matrix (Fin n) (Fin n) ℤ}, Quiv.Reach N X →
          Quiv.Reach B' (Matrix.reindex e e X) := fun {X} hX => by
        induction hX with
        | refl => rw [he]; exact Quiv.Reach.refl _
        | tail _ hst ih =>
          obtain ⟨k, rfl⟩ := hst
          rw [← matrixMutation_reindex]
          exact ih.trans (Quiv.Reach.step _ _)
      exact ⟨Matrix.reindex e e B, key hr.symm, by ext i j; simp⟩
    exact member_of_reach hN' e.symm he' P F S hS

/-- Which semifield is taken makes no difference, as the source remarks: series strongly
isomorphic over one semifield are so over each other one. -/
theorem series_semifield_irrelevant (P Q : Type u) [CoefficientSemifield P]
    [CoefficientSemifield Q] (h : IsStronglyIsomorphicSeries P B B') :
    IsStronglyIsomorphicSeries Q B B' :=
  (series_iff_mutation Q h.1 h.2.1).2 ((series_iff_mutation P h.1 h.2.1).1 h)

/-- The source's form: a strong isomorphism of series comes with a bijection of coefficient
tuples, which sends each member to a strongly isomorphic member. -/
theorem series_bijection (P : Type u) [CoefficientSemifield P]
    (h : IsStronglyIsomorphicSeries P B B') :
    ∃ f : (Fin n → P) ≃ (Fin n' → P), ∀ (F : Type u) [Field F] [Algebra (MonoidAlgebra ℤ P) F]
      (S : SemifieldSeed P F (Fin n)), S.B = B →
      ∃ S' : SemifieldSeed P F (Fin n'), S'.B = B' ∧ S'.y = f S.y ∧ IsStronglyIsomorphic S S' := by
  obtain ⟨N, hN, e, he⟩ := (series_iff_mutation P h.1 h.2.1).1 h
  suffices key : ∀ M ∈ mutationClass B, M.IsSkewSymmetrizable ∧
      ∃ f : (Fin n → P) ≃ (Fin n → P), ∀ (F : Type u) [Field F] [Algebra (MonoidAlgebra ℤ P) F]
        (S : SemifieldSeed P F (Fin n)), S.B = B →
        ∃ U, S.Reachable U ∧ U.B = M ∧ U.y = f S.y by
    obtain ⟨-, f, hf⟩ := key N hN
    refine ⟨f.trans (e.arrowCongr (Equiv.refl P)), fun F _ _ S hS => ?_⟩
    obtain ⟨U, hU, hUB, hUy⟩ := hf F S hS
    obtain ⟨d, hd, hB⟩ := U.skewSymmetrizable
    subst hUB
    let V : SemifieldSeed P F (Fin n') :=
      { x := U.x ∘ e.symm
        y := U.y ∘ e.symm
        B := B'
        algebraicIndependent := U.algebraicIndependent.comp _ e.symm.injective
        generates := by rw [e.symm.surjective.range_comp]; exact U.generates
        skewSymmetrizable :=
          ⟨d ∘ e.symm, fun i => hd _,
            fun i j => by subst he; simpa using hB (e.symm i) (e.symm j)⟩ }
    refine ⟨V, rfl, ?_, strong_trans (strong_of_reachable hU) ?_⟩
    · funext i
      simp [V, hUy]
    · exact of_transports (φ := AlgEquiv.refl) (e := e) (.refl V)
        ⟨fun i => by simp [V], fun i => by simp [V], he⟩
  intro M hM
  induction hM with
  | refl => exact ⟨h.1, Equiv.refl _, fun F _ _ S hS => ⟨S, .refl S, hS, rfl⟩⟩
  | @tail M M' _ hst ih =>
    obtain ⟨hM, f, hf⟩ := ih
    obtain ⟨k, rfl⟩ := hst
    let g (X : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → P) : Fin n → P := fun j =>
      if j = k then (y k)⁻¹ else y j * y k ^ max (X k j) 0 * (y k + 1) ^ (-X k j)
    have hg : ∀ X, X.IsSkewSymmetrizable → ∀ y, g (matrixMutation id X k) (g X y) = y := by
      intro X hX y
      obtain ⟨S, rfl, rfl⟩ := exists_seed P y hX
      exact congrArg SemifieldSeed.y (SemifieldSeed.mutate_mutate S k)
    have hM' := Cluster.isSkewSymmetrizable_matrixMutation hM k
    refine ⟨hM', f.trans ⟨g M, g (matrixMutation id M k), hg M hM, fun y => ?_⟩,
      fun F _ _ S hS => ?_⟩
    · simpa [matrixMutation_matrixMutation] using hg _ hM' y
    · obtain ⟨U, hU, rfl, hUy⟩ := hf F S hS
      refine ⟨U.mutate k, hU.trans (U.reachable_mutate k), rfl, ?_⟩
      funext j
      simp [SemifieldSeed.mutate, g, ← hUy]

/-- Strongly isomorphic series have one rank. -/
theorem series_rank {P : Type u} [CoefficientSemifield P]
    (h : IsStronglyIsomorphicSeries P B B') : n = n' := by
  obtain ⟨-, -, e, -⟩ := (series_iff_mutation P h.1 h.2.1).1 h
  simpa using Fintype.card_congr e

/-- A series strongly isomorphic to one of finite type is of finite type. -/
theorem series_finite
    (h : ∀ (P : Type u) [CoefficientSemifield P], IsStronglyIsomorphicSeries P B B')
    (hf : IsFiniteTypeSeries.{u} B) : IsFiniteTypeSeries.{u} B' := by
  obtain ⟨P, iP, F, iF, iA, S, hS, hfin⟩ := hf
  obtain ⟨F', iF', iA', S', hS', hi⟩ := (@h P iP).2.2.1 F S hS
  exact ⟨P, iP, F', iF', iA', S', hS', strong_isFiniteType hi hfin⟩

end Series

/-- The two orientations of `A₂` give strongly isomorphic series. -/
theorem series_A_two (P : Type u) [CoefficientSemifield P] :
    IsStronglyIsomorphicSeries P typeATwo (-typeATwo) := by
  refine (series_iff_mutation P isSkewSymmetrizable_examples.1
    ⟨fun _ => 1, fun _ => one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩).2
    ⟨_, Relation.ReflTransGen.single ⟨0, rfl⟩, Equiv.refl _, ?_⟩
  decide

/-- The series of types `A₁ × A₁` and `A₂` are not strongly isomorphic. -/
theorem series_not_A_two (P : Type u) [CoefficientSemifield P] :
    ¬ IsStronglyIsomorphicSeries P (0 : Matrix (Fin 2) (Fin 2) ℤ)
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h
  obtain ⟨N, hN, e, he⟩ := (series_iff_mutation P h.1 h.2.1).1 h
  have h0 : N = 0 := by
    clear he
    induction hN with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨k, rfl⟩ := hst
      subst ih
      ext i j
      simp [matrixMutation]
  subst h0
  have := congrFun (congrFun he 0) 1
  simp at this

section Types

variable {n n' : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} {C' : Matrix (Fin n') (Fin n') ℤ}

/-- Two matrices give one type exactly when a renumbering carries one to the other. -/
theorem type_mk_eq_iff (h : C.IsFiniteTypeCartan) (h' : C'.IsFiniteTypeCartan) :
    CartanKillingType.mk C h = CartanKillingType.mk C' h' ↔ C.SameCartanKillingType C' := by
  refine ⟨fun he => ?_, fun he => Quot.sound he⟩
  have hequiv : Equivalence fun
      A A' : Σ n, {C : Matrix (Fin n) (Fin n) ℤ // C.IsFiniteTypeCartan} =>
      A.2.1.SameCartanKillingType A'.2.1 :=
    ⟨fun A => ⟨Equiv.refl _, by simp⟩, fun {A A'} ⟨e, he⟩ => ⟨e.symm, by rw [← he]; ext; simp⟩,
      fun {A A' A''} ⟨e, he⟩ ⟨f, hf⟩ => ⟨e.trans f, by rw [← hf, ← he]; ext; simp⟩⟩
  exact hequiv.eqvGen_iff.1 (Quot.eqvGen_exact he)

/-- Every type is the type of a Cartan matrix of finite type. -/
theorem type_mk_surjective (t : CartanKillingType) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) (h : A.IsFiniteTypeCartan),
      CartanKillingType.mk A h = t := by
  induction t using Quot.ind with
  | _ A => exact ⟨A.1, A.2.1, A.2.2, rfl⟩

/-- Every class is the class of a series of finite type. -/
theorem class_mk_surjective (t : FiniteTypeSeriesClass.{u}) :
    ∃ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℤ) (h : IsFiniteTypeSeries.{u} B),
      FiniteTypeSeriesClass.mk B h = t := by
  induction t using Quot.ind with
  | _ B => exact ⟨B.1, B.2.1, B.2.2, rfl⟩

/-- The members of the type of `C` are exactly the renumberings of `C`. -/
theorem mem_type_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (hA : A.IsFiniteTypeCartan)
    (C : Matrix (Fin n) (Fin n) ℤ) (h : C.IsFiniteTypeCartan) :
    (Quot.mk _ ⟨m, A, hA⟩ : CartanKillingType) = CartanKillingType.mk C h ↔
      A.SameCartanKillingType C :=
  type_mk_eq_iff hA h

/-- A type has one rank. -/
theorem type_rank (h : C.IsFiniteTypeCartan) (h' : C'.IsFiniteTypeCartan)
    (he : CartanKillingType.mk C h = CartanKillingType.mk C' h') : n = n' := by
  obtain ⟨e, -⟩ := (type_mk_eq_iff h h').1 he
  simpa using Fintype.card_congr e

/-- The matrices of types `B₂` and `C₂` give one type. -/
theorem type_B_two_eq_C_two (h : (CartanMatrix.B 2).IsFiniteTypeCartan)
    (h' : (CartanMatrix.C 2).IsFiniteTypeCartan) :
    CartanKillingType.mk _ h = CartanKillingType.mk _ h' :=
  (type_mk_eq_iff h h').2 ⟨Equiv.swap 0 1, by decide⟩

/-- The matrices of types `B₃` and `C₃`, transposes of one another, give two types. -/
theorem exists_type_B_three_ne_C_three :
    ∃ (h : (CartanMatrix.B 3).IsFiniteTypeCartan) (h' : (CartanMatrix.C 3).IsFiniteTypeCartan),
      CartanKillingType.mk _ h ≠ CartanKillingType.mk _ h' := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun he => ?_⟩
  any_goals
    first
    | decide
    | (intro i j; fin_cases i <;> fin_cases j <;> decide)
  obtain ⟨e, he⟩ := (type_mk_eq_iff _ _).1 he
  revert e
  decide

/-- An invariant of types: the sums of the rows of their matrices. -/
def rowSums : CartanKillingType → Multiset ℤ :=
  Quot.lift (fun A => Finset.univ.val.map fun i : Fin A.1 => ∑ j, A.2.1 i j) fun A A' h => by
    obtain ⟨e, he⟩ := h
    rw [← he, ← Multiset.map_univ_val_equiv e, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => by simp [Equiv.sum_comp e.symm (A.2.1 i)]

/-- Values: the matrices of the types `B₃` and `C₃`, with the short root and the long root last.
Rows and columns are not exchanged: the two types have other row sums. -/
theorem rowSums_B_three_C_three :
    ∃ (h : (!![2, -1, 0; -1, 2, -2; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ).IsFiniteTypeCartan)
      (h' : (!![2, -1, 0; -1, 2, -1; 0, -2, 2] : Matrix (Fin 3) (Fin 3) ℤ).IsFiniteTypeCartan),
      rowSums (CartanKillingType.mk _ h) = {1, -1, 1} ∧
        rowSums (CartanKillingType.mk _ h') = {1, 0, 0} := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  any_goals
    first
    | decide
    | (intro i j; fin_cases i <;> fin_cases j <;> decide)

/-- The tables: the type of an indecomposable matrix is that of one of the matrices `Aₙ`, `Bₙ`,
`Cₙ`, `Dₙ`, `E₆`, `E₇`, `E₈`, `F₄` and `G₂`. -/
theorem exists_type_eq_of_isIndecomposable [NeZero n] (h : C.IsFiniteTypeCartan)
    (hC : CartanMatrix.IsIndecomposable C) :
    ∃ (m : ℕ) (X : Matrix (Fin m) (Fin m) ℤ) (hX : X.IsFiniteTypeCartan),
      CartanMatrix.IsDynkin X ∧ CartanKillingType.mk C h = CartanKillingType.mk X hX := by
  obtain ⟨m, X, hX, f, hf, rfl⟩ := (cartanMatrixIsFiniteType_of_minors_pos h.1.diag h.1.nonpos
    (fun i j => (h.1.eq_zero_iff i j).1) h.2).isStandard hC
  let e := (Equiv.ofBijective f hf).symm
  have hX' : (C.submatrix f f).IsFiniteTypeCartan := by
    refine ⟨⟨fun i => h.1.diag _, fun i j hij => h.1.nonpos _ _ (hf.1.ne hij),
      fun i j => h.1.eq_zero_iff _ _⟩, fun s => ?_⟩
    have h := h.2 (s.map ⟨f, hf.1⟩)
    rwa [← Matrix.det_submatrix_equiv_self (s.equivMap ⟨f, hf.1⟩), submatrix_submatrix] at h
  exact ⟨m, _, hX', hX, (type_mk_eq_iff h hX').2 ⟨e, rfl⟩⟩

/-- Two series of finite type give one class exactly when they are strongly isomorphic. -/
theorem class_mk_eq_iff {B : Matrix (Fin n) (Fin n) ℤ} {B' : Matrix (Fin n') (Fin n') ℤ}
    (h : IsFiniteTypeSeries.{u} B) (h' : IsFiniteTypeSeries.{u} B') :
    FiniteTypeSeriesClass.mk B h = FiniteTypeSeriesClass.mk B' h' ↔
      ∀ (P : Type u) [CoefficientSemifield P], IsStronglyIsomorphicSeries P B B' := by
  refine ⟨fun he => ?_, fun he => Quot.sound he⟩
  have hequiv : Equivalence fun A A' :
      Σ n, {B : Matrix (Fin n) (Fin n) ℤ // IsFiniteTypeSeries.{u} B} =>
      ∀ (P : Type u) [CoefficientSemifield P], IsStronglyIsomorphicSeries P A.2.1 A'.2.1 :=
    ⟨fun A P _ => series_refl P (finite_skew A.2.2), fun h P _ => series_symm (h P),
      fun h h' P _ => series_trans (h P) (h' P)⟩
  exact hequiv.eqvGen_iff.1 (Quot.eqvGen_exact he)

/-- The members of the class of the series of `B` are exactly the series strongly isomorphic to
it. -/
theorem mem_class_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (hA : IsFiniteTypeSeries.{u} A)
    (B : Matrix (Fin n) (Fin n) ℤ) (h : IsFiniteTypeSeries.{u} B) :
    (Quot.mk _ ⟨m, A, hA⟩ : FiniteTypeSeriesClass.{u}) = FiniteTypeSeriesClass.mk B h ↔
      ∀ (P : Type u) [CoefficientSemifield P], IsStronglyIsomorphicSeries P A B :=
  class_mk_eq_iff hA h

/-- Types `A₁ × A₁` and `A₂` give two classes. -/
theorem class_A_two_ne (h : IsFiniteTypeSeries.{u} (0 : Matrix (Fin 2) (Fin 2) ℤ))
    (h' : IsFiniteTypeSeries.{u} (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ)) :
    FiniteTypeSeriesClass.mk _ h ≠ FiniteTypeSeriesClass.mk _ h' :=
  fun he => series_not_A_two One.{u} ((class_mk_eq_iff _ _).1 he One.{u})

/-- The two orientations of `A₂` give one class. -/
theorem class_A_two_eq (h : IsFiniteTypeSeries.{u} (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ))
    (h' : IsFiniteTypeSeries.{u} (-(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ))) :
    FiniteTypeSeriesClass.mk _ h = FiniteTypeSeriesClass.mk _ h' :=
  (class_mk_eq_iff h h').2 fun P _ => series_A_two P

/-- Value: the linear quiver and the oriented triangle, which no renumbering carries to one another,
are both of type `A₃` and give one class. -/
theorem exists_class_A_three_eq :
    ∃ (h : IsFiniteTypeSeries.{u} (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ))
      (h' : IsFiniteTypeSeries.{u} (!![0, -1, 1; 1, 0, -1; -1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ)),
      FiniteTypeSeriesClass.mk _ h = FiniteTypeSeriesClass.mk _ h' := by
  have hB : (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ).IsSkewSymmetrizable :=
    ⟨fun _ => 1, fun _ => one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩
  have hB' : (!![0, -1, 1; 1, 0, -1; -1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).IsSkewSymmetrizable :=
    ⟨fun _ => 1, fun _ => one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩
  have h (P : Type u) [CoefficientSemifield P] :
      IsStronglyIsomorphicSeries P (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ)
        !![0, -1, 1; 1, 0, -1; -1, 1, 0] :=
    (series_iff_mutation P hB hB').2
      ⟨_, Relation.ReflTransGen.single ⟨1, rfl⟩, Equiv.refl _, by decide⟩
  have hf : IsFiniteTypeSeries.{u}
      (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) := by
    refine finite_of_companion hB ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
      first
      | decide
      | (intro i j; fin_cases i <;> fin_cases j <;> decide)
  exact ⟨hf, series_finite h hf, (class_mk_eq_iff _ _).2 h⟩

end Types

end StandardForms.ClusterTypeTest
