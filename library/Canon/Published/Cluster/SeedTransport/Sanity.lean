/-
Tests for the transport of seeds.
-/
import Canon.Published.Cluster.SeedTransport
import Canon.Published.Cluster.SeedRelabelling
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.InitialSeed

/-!
# Tests for the transport of seeds

* Transports have identities, inverses and composites; the identity of the ambient field transports
  a seed into its relabellings alone.
* An isomorphism that transports one seed into another transports every seed of the first cluster
  algebra into a seed of the second one, and carries cluster variables onto cluster variables.
* The isomorphism and the bijection of the labels determine each other. A bijection comes from an
  isomorphism exactly when the coefficients and the exchange matrices agree along it.
* Values: a seed of rank two and the seed with exchanged labels; seeds of rank one with different
  coefficients.
-/

namespace Published.Cluster.SeedTransportSanity

open ClusterAlgebra _root_.Cluster _root_.Cluster.SemifieldSeed

variable {P : Type*} [CoefficientSemifield P] {F F' F'' : Type*} [Field F] [Field F'] [Field F'']
  [Algebra (MonoidAlgebra ℤ P) F] [Algebra (MonoidAlgebra ℤ P) F'] [Algebra (MonoidAlgebra ℤ P) F'']
  {ι ι' ι'' : Type*} {φ : F ≃ₐ[MonoidAlgebra ℤ P] F'} {σ : ι ≃ ι'} {S : SemifieldSeed P F ι}
  {S' : SemifieldSeed P F' ι'}

/-! ### A groupoid -/

/-- Property. The identity transports a seed into the seeds with permuted labels, and into no other
seed. -/
theorem transports_refl_iff {S S' : SemifieldSeed P F ι} {σ : Equiv.Perm ι} :
    Transports AlgEquiv.refl σ S S' ↔ S = relabel S' σ :=
  ⟨fun h => SemifieldSeed.ext (funext h.map_x) (funext fun i => (h.y_eq i).symm)
      (Matrix.ext fun i j => (h.B_eq i j).symm),
    fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩

/-- Property. Without a change of labels the identity transports a seed into itself alone. -/
theorem transports_refl_refl_iff {S S' : SemifieldSeed P F ι} :
    Transports AlgEquiv.refl (Equiv.refl ι) S S' ↔ S = S' :=
  transports_refl_iff

/-- Property. The inverse isomorphism transports the second seed into the first one. -/
theorem transports_symm (h : Transports φ σ S S') : Transports φ.symm σ.symm S' S where
  map_x i := φ.symm_apply_eq.2 (by rw [h.map_x, σ.apply_symm_apply])
  y_eq i := by rw [← h.y_eq, σ.apply_symm_apply]
  B_eq i j := by rw [← h.B_eq, σ.apply_symm_apply, σ.apply_symm_apply]

/-- Property. Transports can be composed. -/
theorem transports_trans {φ' : F' ≃ₐ[MonoidAlgebra ℤ P] F''} {σ' : ι' ≃ ι''}
    {S'' : SemifieldSeed P F'' ι''} (h : Transports φ σ S S') (h' : Transports φ' σ' S' S'') :
    Transports (φ.trans φ') (σ.trans σ') S S'' where
  map_x i := (congrArg φ' (h.map_x i)).trans (h'.map_x _)
  y_eq i := (h'.y_eq _).trans (h.y_eq i)
  B_eq i j := (h'.B_eq _ _).trans (h.B_eq i j)

/-- Property. The isomorphism determines the bijection of the labels. -/
theorem transports_label_unique {σ' : ι ≃ ι'} (h : Transports φ σ S S')
    (h' : Transports φ σ' S S') : σ = σ' :=
  Equiv.ext fun i => S'.algebraicIndependent.injective ((h.map_x i).symm.trans (h'.map_x i))

/-! ### Mutations -/

/-- The isomorphism carries coefficients to coefficients. -/
theorem map_coeff (φ : F ≃ₐ[MonoidAlgebra ℤ P] F') (p : P) : φ (coeff p) = coeff p :=
  φ.commutes _

/-- The isomorphism carries exchange variables to exchange variables. -/
theorem map_exchangeVariable [Fintype ι] [Fintype ι'] (h : Transports φ σ S S') (k : ι) :
    φ (S.exchangeVariable k) = S'.exchangeVariable (σ k) := by
  have h1 : ∀ f : ι' → ℕ, ∏ i, S'.x (σ i) ^ f (σ i) = ∏ i, S'.x i ^ f i := fun f =>
    Equiv.prod_comp σ fun i => S'.x i ^ f i
  simp only [exchangeVariable, map_div₀, map_add, map_mul, map_prod, map_pow, map_coeff, h.map_x,
    ← h.y_eq, ← h.B_eq]
  rw [h1 fun i => (S'.B i (σ k)).toNat, h1 fun i => (-S'.B i (σ k)).toNat]

/-- Property. An isomorphism that transports one seed into another also transports the seeds that
result from them by mutations at corresponding labels. -/
theorem transports_mutate [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (h : Transports φ σ S S') (k : ι) : Transports φ σ (S.mutate k) (S'.mutate (σ k)) where
  map_x i := by
    rcases eq_or_ne i k with rfl | hi
    · simpa [mutate] using map_exchangeVariable h i
    · simpa [mutate, hi] using h.map_x i
  y_eq i := by simp [mutate, h.y_eq, h.B_eq]
  B_eq i j := by simp [mutate, matrixMutation, h.B_eq]

/-- Property. An isomorphism that transports some seed of one cluster algebra into a seed of another
one transports every seed of the first into a seed of the second. -/
theorem exists_transports_of_reachable [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (h : Transports φ σ S S') {T : SemifieldSeed P F ι} (hT : S.Reachable T) :
    ∃ T', S'.Reachable T' ∧ Transports φ σ T T' := by
  induction hT with
  | refl => exact ⟨S', Reachable.refl _, h⟩
  | tail _ hT ih =>
    obtain ⟨k, rfl⟩ := hT
    obtain ⟨T', hT', hT''⟩ := ih
    exact ⟨T'.mutate (σ k), hT'.tail ⟨_, rfl⟩, transports_mutate hT'' k⟩

/-- Property. Such an isomorphism carries the cluster variables of the first cluster algebra onto
those of the second one. -/
theorem image_clusterVariables [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (h : Transports φ σ S S') : φ '' S.clusterVariables = S'.clusterVariables := by
  refine Set.Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨T, hT, i, rfl⟩ := mem_clusterVariables.1 hz
    obtain ⟨T', hT', h'⟩ := exists_transports_of_reachable h hT
    exact mem_clusterVariables.2 ⟨T', hT', σ i, (h'.map_x i).symm⟩
  · obtain ⟨T', hT', i, rfl⟩ := mem_clusterVariables.1 hz
    obtain ⟨T, hT, h'⟩ := exists_transports_of_reachable (transports_symm h) hT'
    exact ⟨_, mem_clusterVariables.2 ⟨T, hT, σ.symm i, rfl⟩,
      φ.symm_apply_eq.1 (h'.map_x i) |>.symm⟩

/-! ### Existence -/

/-- The field `F` consists of the fractions of polynomials in the cluster variables of a seed. -/
theorem isFractionRing_cluster (S : SemifieldSeed P F ι) :
    let _ := (MvPolynomial.aeval (R := MonoidAlgebra ℤ P) S.x).toRingHom.toAlgebra
    IsFractionRing (MvPolynomial ι (MonoidAlgebra ℤ P)) F := by
  let _ := (MvPolynomial.aeval (R := MonoidAlgebra ℤ P) S.x).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial ι (MonoidAlgebra ℤ P)) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 S.algebraicIndependent
  refine IsFractionRing.of_field _ _ fun z => ?_
  have hle : Subring.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range S.x) ≤
      (MvPolynomial.aeval (R := MonoidAlgebra ℤ P) S.x).toRingHom.range := by
    rw [Subring.closure_le]
    rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C r, MvPolynomial.aeval_C _ _⟩
    · exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 (S.generates ▸ Subfield.mem_top z)
  obtain ⟨p, rfl⟩ := hle ha
  obtain ⟨q, rfl⟩ := hle hb
  exact ⟨p, q, rfl⟩

/-- Property. The bijection of the labels determines the isomorphism. -/
theorem transports_unique {ψ : F ≃ₐ[MonoidAlgebra ℤ P] F'} (h : Transports φ σ S S')
    (h' : Transports ψ σ S S') : φ = ψ := by
  have h1 : (φ : F →+* F') = ψ := by
    refine RingHom.eq_of_eqOn_of_field_closure_eq_top S.generates ?_
    rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact (φ.commutes r).trans (ψ.commutes r).symm
    · exact (h.map_x i).trans (h'.map_x i).symm
  exact AlgEquiv.ext (RingHom.congr_fun h1)

/-- Property. A bijection of the labels comes from an isomorphism of the ambient fields that
transports the one seed into the other if and only if the coefficients and the exchange matrices
agree along it, and then the isomorphism is unique. -/
theorem existsUnique_transports_iff :
    (∃! φ, Transports φ σ S S') ↔
      (∀ i, S'.y (σ i) = S.y i) ∧ ∀ i j, S'.B (σ i) (σ j) = S.B i j := by
  refine ⟨fun ⟨φ, h, _⟩ => ⟨h.y_eq, h.B_eq⟩, fun h => ?_⟩
  let f := MvPolynomial.aeval (R := MonoidAlgebra ℤ P) S.x
  let f' := MvPolynomial.aeval (R := MonoidAlgebra ℤ P) S'.x
  let e : F ≃+* F' :=
    letI := f.toRingHom.toAlgebra
    letI := f'.toRingHom.toAlgebra
    haveI := isFractionRing_cluster S
    haveI := isFractionRing_cluster S'
    IsFractionRing.ringEquivOfRingEquiv
      (MvPolynomial.renameEquiv (MonoidAlgebra ℤ P) σ).toRingEquiv
  have he : ∀ p, e (f p) = f' (MvPolynomial.rename σ p) := fun p =>
    letI := f.toRingHom.toAlgebra
    letI := f'.toRingHom.toAlgebra
    haveI := isFractionRing_cluster S
    haveI := isFractionRing_cluster S'
    IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (MvPolynomial.renameEquiv (MonoidAlgebra ℤ P) σ).toRingEquiv p
  have h1 : ∀ r, e (algebraMap _ F r) = algebraMap _ F' r := fun r => by
    simpa [f, f'] using he (MvPolynomial.C r)
  have h2 : Transports (AlgEquiv.ofRingEquiv (f := e) h1) σ S S' :=
    ⟨fun i => by simpa [f, f'] using he (MvPolynomial.X i), h.1, h.2⟩
  exact ⟨_, h2, fun φ hφ => transports_unique hφ h2⟩

/-! ### Values -/

open StatementNotions in
/-- Example. The identity transports a seed of rank two with the exchange matrix `[[0, 2], [-1, 0]]`
into the seed with exchanged labels, whose exchange matrix is `[[0, -1], [2, 0]]`. -/
theorem transports_swap (y : Fin 2 → Tropical ℤ)
    (h : (!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizable) :
    Transports AlgEquiv.refl (Equiv.swap 0 1) (initialSeed y _ h)
      (relabel (initialSeed y _ h) (Equiv.swap 0 1)) :=
  ⟨fun i => by simp [relabel], fun i => by simp [relabel], fun i j => by simp [relabel]⟩

open StatementNotions in
/-- Non-example. The identity does not transport a seed of rank two into the seed with exchanged
labels as long as the labels are kept. -/
theorem not_transports_refl_swap
    (h : (0 : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizable) :
    ¬ Transports AlgEquiv.refl (Equiv.refl _) (initialSeed (P := Tropical ℤ) 1 _ h)
      (relabel (initialSeed 1 _ h) (Equiv.swap 0 1)) := fun h' =>
  absurd ((initialSeed (P := Tropical ℤ) 1 _ h).algebraicIndependent.injective (h'.map_x 0))
    (by simp)

open StatementNotions in
/-- Non-example. No isomorphism transports a seed of rank one with the coefficient `1` into a seed
with the coefficient `2`, read in the tropical semifield of the integers. -/
theorem not_transports_of_coefficients
    (h : (0 : Matrix (Fin 1) (Fin 1) ℤ).IsSkewSymmetrizable)
    (φ : AmbientField (Tropical ℤ) (Fin 1) ≃ₐ[MonoidAlgebra ℤ (Tropical ℤ)] AmbientField _ (Fin 1))
    (σ : Equiv.Perm (Fin 1)) :
    ¬ Transports φ σ (initialSeed (fun _ => Tropical.trop 1) _ h)
      (initialSeed (fun _ => Tropical.trop 2) _ h) := fun h' =>
  absurd (Tropical.trop_injective (show Tropical.trop (2 : ℤ) = Tropical.trop 1 from h'.y_eq 0))
    (by norm_num)

end Published.Cluster.SeedTransportSanity
