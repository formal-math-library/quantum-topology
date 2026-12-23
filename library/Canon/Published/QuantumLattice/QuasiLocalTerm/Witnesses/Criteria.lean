import Canon.Published.QuantumLattice.QuasiLocalTerm
import Canon.Lemmas.Quantum.Lattice.LocalUnits

/-!
# Criteria for quasi-local observables

An element of the quasi-local algebra of a quantum lattice system is quasi-local at a site `j` when
its commutators with the observables of a single site decay faster than any power of the distance of
this site from `j`. If the number of sites in a ball grows at most like a power of the radius, this
can be said in two other ways: the element nearly commutes with the observables of all regions far
from `j`, and it can be approximated by observables of balls about `j`.

The proofs average over the unitary operators of the sites. The signed permutation matrices form a
finite group of unitaries that spans the matrix algebra of a site, so the average of the conjugates
of an element by them commutes with the observables of the site.

## Main results

* `Published.QuantumLattice.norm_commutator_le_sum`: the commutator with an observable of a finite
  volume is bounded by the sum of those with observables of its sites.
* `Published.QuantumLattice.isQuasiLocalAt_iff_volume`: the criterion by commutators with regions.
* `Published.QuantumLattice.isQuasiLocalAt_iff_approx`: the criterion by approximation.
-/

open Asymptotics Filter Matrix Topology Quantum.Lattice

namespace Published.QuantumLattice

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The signed permutation matrix that sends the basis vector `b` to `ε b` times the basis vector
`σ b`. -/
def signedPermMatrix (g : Equiv.Perm C × (C → ℤˣ)) : Matrix C C ℂ :=
  Matrix.of fun a b => if a = g.1 b then ((g.2 b : ℤ) : ℂ) else 0

/-- Signed permutation matrices multiply as signed permutations do. -/
theorem signedPermMatrix_mul (g h : Equiv.Perm C × (C → ℤˣ)) :
    signedPermMatrix g * signedPermMatrix h =
      signedPermMatrix (g.1 * h.1, fun b => g.2 (h.1 b) * h.2 b) := by
  ext a b
  simp only [signedPermMatrix, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (h.1 b)]
  · by_cases hab : a = g.1 (h.1 b) <;> simp [hab]
  · intro c _ hc
    simp [hc]
  · simp

/-- Signed permutation matrices are unitary. -/
theorem signedPermMatrix_mem_unitary (g : Equiv.Perm C × (C → ℤˣ)) :
    signedPermMatrix g ∈ unitary (Matrix C C ℂ) := by
  have h1 : ∀ u : ℤˣ, ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := fun u => by
    obtain rfl | rfl := Int.units_eq_one_or u <;> simp
  have h : star (signedPermMatrix g) * signedPermMatrix g = 1 := by
    ext a b
    simp only [signedPermMatrix, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (g.1 b)]
    · by_cases hab : a = b
      · subst hab; simp [h1]
      · simp [hab, g.1.injective.eq_iff, Ne.symm hab]
    · intro c _ hc; simp [hc]
    · simp
  exact Unitary.mem_iff.2 ⟨h, mul_eq_one_comm.1 h⟩

omit [Fintype C] in
/-- A single-entry matrix is half the difference of two signed permutation matrices. -/
theorem single_eq_signedPermMatrix (a b : C) :
    Matrix.single a b (1 : ℂ) = (2⁻¹ : ℂ) • (signedPermMatrix (Equiv.swap a b, 1) -
      signedPermMatrix (Equiv.swap a b, fun c => if c = b then -1 else 1)) := by
  ext c e
  simp only [signedPermMatrix, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.single_apply, Pi.one_apply, smul_eq_mul]
  by_cases he : e = b
  · subst he
    rw [Equiv.swap_apply_right]
    by_cases hc : c = a
    · subst hc; norm_num
    · simp [hc, Ne.symm hc]
  · have : ¬(a = c ∧ b = e) := fun h => he h.2.symm
    simp [he, this]

section Algebra

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]

/-- The average of the conjugates of `x` by the signed permutations of a matrix algebra. -/
noncomputable def signedAverage (φ : Matrix C C ℂ →⋆ₐ[ℂ] B) (x : B) : B :=
  ((Fintype.card (Equiv.Perm C × (C → ℤˣ)) : ℂ))⁻¹ • ∑ g : Equiv.Perm C × (C → ℤˣ),
    φ (signedPermMatrix g) * x * star (φ (signedPermMatrix g))

variable (φ : Matrix C C ℂ →⋆ₐ[ℂ] B)

/-- The signed permutation matrices are unitary elements of the algebra. -/
theorem map_signedPermMatrix_mem_unitary (g : Equiv.Perm C × (C → ℤˣ)) :
    φ (signedPermMatrix g) ∈ unitary B :=
  Unitary.map_mem φ (signedPermMatrix_mem_unitary g)

/-- The average commutes with the matrix algebra. -/
theorem commute_signedAverage (x : B) (M : Matrix C C ℂ) : Commute (signedAverage φ x) (φ M) := by
  have key (h : Equiv.Perm C × (C → ℤˣ)) :
      Commute (signedAverage φ x) (φ (signedPermMatrix h)) := by
    refine Commute.smul_left ?_ _
    rw [commute_iff_eq, Finset.sum_mul, Finset.mul_sum]
    let e : Equiv.Perm C × (C → ℤˣ) ≃ Equiv.Perm C × (C → ℤˣ) :=
      Equiv.prodShear (Equiv.mulLeft h.1) fun σ => Equiv.mulLeft fun b => h.2 (σ b)
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    have he : signedPermMatrix (e g) = signedPermMatrix h * signedPermMatrix g :=
      (signedPermMatrix_mul h g).symm
    have hu := (Unitary.mem_iff.1 (map_signedPermMatrix_mem_unitary φ h)).1
    rw [he, map_mul, star_mul]
    simp only [mul_assoc, hu, mul_one]
  have hs (a b : C) : Commute (signedAverage φ x) (φ (Matrix.single a b 1)) := by
    rw [single_eq_signedPermMatrix, map_smul, map_sub]
    exact ((key _).sub_right (key _)).smul_right _
  rw [matrix_eq_sum_single M, map_sum]
  refine Commute.sum_right _ _ _ fun a _ => ?_
  rw [map_sum]
  refine Commute.sum_right _ _ _ fun b _ => ?_
  have : Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : ℂ) := by simp
  rw [this, map_smul]
  exact (hs a b).smul_right _

/-- Elements that commute with `x` and with the matrix algebra commute with the average. -/
theorem commute_signedAverage_of_commute {x z : B} (hx : Commute x z)
    (hz : ∀ M : Matrix C C ℂ, Commute (φ M) z) : Commute (signedAverage φ x) z := by
  refine Commute.smul_left (Commute.sum_left _ _ _ fun g _ => ?_) _
  refine ((hz _).mul_left hx).mul_left ?_
  rw [← map_star]
  exact hz _

/-- The average is additive. -/
theorem signedAverage_add (x y : B) :
    signedAverage φ (x + y) = signedAverage φ x + signedAverage φ y := by
  simp only [signedAverage, ← smul_add, ← Finset.sum_add_distrib, mul_add, add_mul]

/-- The average is homogeneous. -/
theorem signedAverage_smul (c : ℂ) (x : B) :
    signedAverage φ (c • x) = c • signedAverage φ x := by
  simp only [signedAverage, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  rw [smul_comm]

/-- The average of a matrix is a multiple of the identity. -/
theorem exists_signedAverage_eq_smul_one (M : Matrix C C ℂ) :
    ∃ c : ℂ, signedAverage (StarAlgHom.id ℂ (Matrix C C ℂ)) M = c • 1 := by
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j =>
    (commute_signedAverage (StarAlgHom.id ℂ (Matrix C C ℂ)) M (Matrix.single i j 1)).symm
  exact ⟨c, hc.symm.trans (by rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal])⟩

/-- The average of a matrix times an element that commutes with all matrices is a multiple of this
element. -/
theorem exists_signedAverage_mul_eq_smul (M : Matrix C C ℂ) {z : B}
    (hz : ∀ M : Matrix C C ℂ, Commute (φ M) z) : ∃ c : ℂ, signedAverage φ (φ M * z) = c • z := by
  obtain ⟨c, hc⟩ := exists_signedAverage_eq_smul_one M
  refine ⟨c, ?_⟩
  have h : signedAverage φ (φ M * z) =
      φ (signedAverage (StarAlgHom.id ℂ (Matrix C C ℂ)) M) * z := by
    have hid (N : Matrix C C ℂ) : StarAlgHom.id ℂ (Matrix C C ℂ) N = N := rfl
    simp only [signedAverage, map_smul, map_sum, map_mul, smul_mul_assoc, Finset.sum_mul, hid,
      ← map_star]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_assoc _ (φ M * z), mul_assoc (φ M), ← (hz _).eq]
    simp only [mul_assoc]
  rw [h, hc, map_smul, map_one, smul_mul_assoc, one_mul]

end Algebra

variable {A : Type*} [CStarAlgebra A] (φ : Matrix C C ℂ →⋆ₐ[ℂ] A)

/-- The average of finitely many elements of norm at most `δ` has norm at most `δ`. -/
theorem norm_inv_card_smul_sum_le {G : Type*} [Fintype G] [Nonempty G] {f : G → A} {δ : ℝ}
    (h : ∀ g, ‖f g‖ ≤ δ) : ‖(Fintype.card G : ℂ)⁻¹ • ∑ g, f g‖ ≤ δ := by
  have h1 : ‖∑ g, f g‖ ≤ Fintype.card G * δ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun g _ => h g).trans_eq ?_)
    simp
  have h2 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  exact (inv_mul_le_iff₀ h2).2 h1

/-- The average does not increase distances. -/
theorem norm_signedAverage_sub_le (x y : A) :
    ‖signedAverage φ x - signedAverage φ y‖ ≤ ‖x - y‖ := by
  have h : signedAverage φ x - signedAverage φ y =
      (Fintype.card (Equiv.Perm C × (C → ℤˣ)) : ℂ)⁻¹ • ∑ g : Equiv.Perm C × (C → ℤˣ),
        φ (signedPermMatrix g) * (x - y) * star (φ (signedPermMatrix g)) := by
    simp only [signedAverage, ← smul_sub, ← Finset.sum_sub_distrib, mul_sub, sub_mul]
  rw [h]
  refine norm_inv_card_smul_sum_le fun g => ?_
  have hu := map_signedPermMatrix_mem_unitary φ g
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu), CStarRing.norm_mem_unitary_mul _ hu]

/-- An element that nearly commutes with the unitaries of the matrix algebra is near to its
average. -/
theorem norm_sub_signedAverage_le {x : A} {δ : ℝ}
    (h : ∀ M ∈ unitary (Matrix C C ℂ), ‖x * φ M - φ M * x‖ ≤ δ) :
    ‖x - signedAverage φ x‖ ≤ δ := by
  have hN : (Fintype.card (Equiv.Perm C × (C → ℤˣ)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hx : x - signedAverage φ x =
      (Fintype.card (Equiv.Perm C × (C → ℤˣ)) : ℂ)⁻¹ • ∑ g : Equiv.Perm C × (C → ℤˣ),
        (x - φ (signedPermMatrix g) * x * star (φ (signedPermMatrix g))) := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rfl
  rw [hx]
  refine norm_inv_card_smul_sum_le fun g => ?_
  have hu := map_signedPermMatrix_mem_unitary φ g
  have h1 := (Unitary.mem_iff.1 hu).2
  have h2 : x - φ (signedPermMatrix g) * x * star (φ (signedPermMatrix g)) =
      (x * φ (signedPermMatrix g) - φ (signedPermMatrix g) * x) *
        star (φ (signedPermMatrix g)) := by
    rw [sub_mul, mul_assoc x, h1, mul_one]
  rw [h2, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu)]
  exact h _ (signedPermMatrix_mem_unitary g)

/-- A unitary element has norm at most one. -/
theorem norm_le_one_of_mem_unitary {B : Type*} [CStarAlgebra B] {u : B} (hu : u ∈ unitary B) :
    ‖u‖ ≤ 1 := by
  nontriviality B
  exact (CStarRing.norm_of_mem_unitary hu).le

section Region

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The matrices of the observables at a site, as elements of the quasi-local algebra. -/
noncomputable def siteMatrixHom (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A) (k : V) :
    Matrix (∀ x : ({k} : Finset V), Fin (d x)) (∀ x : ({k} : Finset V), Fin (d x)) ℂ →⋆ₐ[ℂ] A :=
  (ι {k}).comp (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ∀ x : ({k} : Finset V), Fin (d x)) :
    Matrix _ _ ℂ →⋆ₐ[ℂ] VolumeOp d {k})

/-- A single-entry operator of a volume is a product operator. -/
theorem matrixUnit_eq_productOp_single {X : Finset V} (u v : ∀ x : X, Fin (d x)) :
    matrixUnit X u v = productOp fun x => Matrix.single (u x) (v x) 1 := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_matrixUnit, opMatrix_productOp]
  simp only [Matrix.single_apply, Fintype.prod_boole, funext_iff, forall_and]

/-- An element that commutes with the observables of each site of a finite volume commutes with
the observables of the volume. -/
theorem commute_volume (hι : IsQuasiLocalAlgebra d ι) {y : A} {Y : Finset V}
    (hc : ∀ k ∈ Y, ∀ b : VolumeOp d {k}, Commute y (ι {k} b)) (b : VolumeOp d Y) :
    Commute y (ι Y b) := by
  have h1 (X : Finset V) (hX : X ⊆ Y) (u : ∀ x : X, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
      Commute y (ι X (productOp u)) := by
    induction X using Finset.induction_on with
    | empty =>
      have : productOp u = 1 := by
        rw [← productOp_one (d := d) (Λ := ∅)]
        congr 1
        exact funext fun x => absurd x.2 (Finset.notMem_empty _)
      rw [this, map_one]
      exact Commute.one_right y
    | insert k X hk ih =>
      have hk1 : {k} ⊆ insert k X := by simp
      have hk2 : X ⊆ insert k X := Finset.subset_insert k X
      rw [productOp_eq_mul hk1 hk2 (Finset.disjoint_singleton_left.2 hk) rfl, map_mul,
        hι.apply_includeOp, hι.apply_includeOp]
      exact (hc k (hX (Finset.mem_insert_self k X)) _).mul_right (ih (hk2.trans hX) _)
  rw [eq_sum_opMatrix_smul_matrixUnit b, map_sum]
  refine Commute.sum_right _ _ _ fun u _ => ?_
  rw [map_sum]
  refine Commute.sum_right _ _ _ fun v _ => ?_
  rw [map_smul, matrixUnit_eq_productOp_single]
  exact (h1 Y subset_rfl _).smul_right _

/-- The average over a site of an observable of a finite volume is an observable of the other sites
of the volume. -/
theorem signedAverage_mem_range (hι : IsQuasiLocalAlgebra d ι) (k : V) {Z : Finset V}
    (a : VolumeOp d Z) : signedAverage (siteMatrixHom ι k) (ι Z a) ∈ Set.range (ι (Z.erase k)) := by
  set φ := siteMatrixHom ι k
  have hφ (b : VolumeOp d {k}) : ι {k} b = φ ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm b) :=
    congrArg (ι {k}) (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ)) b).symm
  have hz (b : VolumeOp d (Z.erase k)) (M) : Commute (φ M) (ι (Z.erase k) b) :=
    hι.commute_apply (by simp) _ b
  have h1 (u : ∀ x : Z, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
      signedAverage φ (ι Z (productOp u)) ∈ Set.range (ι (Z.erase k)) := by
    by_cases hk : k ∈ Z
    · have hk1 : {k} ⊆ Z := by simpa using hk
      rw [productOp_eq_mul hk1 (Finset.erase_subset k Z) (by simp) (by simp [hk]), map_mul,
        hι.apply_includeOp, hι.apply_includeOp, hφ]
      obtain ⟨c, hc⟩ := exists_signedAverage_mul_eq_smul φ _ (hz _)
      rw [hc, ← map_smul]
      exact ⟨_, rfl⟩
    · have hk1 : Z.erase k = Z := Finset.erase_eq_of_notMem hk
      obtain ⟨c, hc⟩ := exists_signedAverage_mul_eq_smul φ 1 (z := ι Z (productOp u)) fun M =>
        hι.commute_apply (Finset.disjoint_singleton_left.2 hk) _ _
      rw [map_one, one_mul] at hc
      rw [hc, hk1, ← map_smul]
      exact ⟨_, rfl⟩
  let N : Submodule ℂ A :=
    { carrier := {x | signedAverage φ x ∈ Set.range (ι (Z.erase k))}
      add_mem' := by
        rintro x y ⟨b, hb⟩ ⟨c, hc⟩
        exact ⟨b + c, by rw [map_add, hb, hc, signedAverage_add]⟩
      zero_mem' := ⟨0, by rw [map_zero]; simp [signedAverage]⟩
      smul_mem' := by
        rintro c x ⟨b, hb⟩
        exact ⟨c • b, by rw [map_smul, hb, signedAverage_smul]⟩ }
  change ι Z a ∈ N
  rw [eq_sum_opMatrix_smul_matrixUnit a, map_sum]
  refine N.sum_mem fun u _ => ?_
  rw [map_sum]
  refine N.sum_mem fun v _ => ?_
  rw [map_smul, matrixUnit_eq_productOp_single]
  exact N.smul_mem _ (h1 _)

/-- The average over the sites of a finite volume `Y`: a map that does not increase distances, whose
values commute with the observables of the sites of `Y`, that sends observables of a finite volume
to observables of its sites outside `Y`, and that moves an element at most by the sum of its
commutators with the observables of the sites of `Y`. -/
theorem exists_average (hι : IsQuasiLocalAlgebra d ι) (Y : Finset V) :
    ∃ E : A → A, (∀ x y, ‖E x - E y‖ ≤ ‖x - y‖) ∧
      (∀ x, ∀ k ∈ Y, ∀ b : VolumeOp d {k}, Commute (E x) (ι {k} b)) ∧
      (∀ (Z : Finset V) (a : VolumeOp d Z), E (ι Z a) ∈ Set.range (ι (Z \ Y))) ∧
      ∀ (h : A) (δ : V → ℝ), (∀ (k : V) (b : VolumeOp d {k}), ‖b‖ ≤ 1 →
        ‖h * ι {k} b - ι {k} b * h‖ ≤ δ k) → ‖h - E h‖ ≤ ∑ k ∈ Y, δ k := by
  induction Y using Finset.induction_on with
  | empty =>
    exact ⟨id, by simp, by simp, fun Z a => by rw [Finset.sdiff_empty]; exact ⟨a, rfl⟩, by simp⟩
  | insert k Y hk ih =>
    obtain ⟨E, h1, h2, h3, h4⟩ := ih
    let φ := siteMatrixHom ι k
    have hφ (b : VolumeOp d {k}) : ι {k} b = φ ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm b) := by
      exact congrArg (ι {k})
        (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ)) b).symm
    refine ⟨fun x => signedAverage φ (E x), fun x y => ?_, fun x k' hk' b => ?_, fun Z a => ?_,
      fun h δ hδ => ?_⟩
    · exact (norm_signedAverage_sub_le φ _ _).trans (h1 x y)
    · obtain rfl | hY := Finset.mem_insert.1 hk'
      · rw [hφ]
        exact commute_signedAverage φ _ _
      · refine commute_signedAverage_of_commute φ (h2 x k' hY b) fun M => ?_
        have hne : k ≠ k' := fun e => hk (e ▸ hY)
        exact hι.commute_apply (Finset.disjoint_singleton.2 hne) _ b
    · obtain ⟨c, hc⟩ := h3 Z a
      have h5 := signedAverage_mem_range hι k c
      rw [hc, ← Finset.sdiff_singleton_eq_erase, sdiff_sdiff_left] at h5
      have h6 : Y ⊔ {k} = insert k Y := by
        rw [Finset.sup_eq_union, Finset.union_comm]; rfl
      rwa [h6] at h5
    · rw [Finset.sum_insert hk]
      have h5 : ‖h - signedAverage φ h‖ ≤ δ k := norm_sub_signedAverage_le φ fun M hM => by
        exact hδ k (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
          (norm_le_one_of_mem_unitary (Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ)) hM))
      exact (norm_sub_le_norm_sub_add_norm_sub _ (signedAverage φ h) _).trans
        (add_le_add h5 ((norm_signedAverage_sub_le φ h _).trans (h4 h δ hδ)))

/-- The commutator of an element with an observable of a finite volume is bounded by the sum of its
commutators with the observables of the sites of the volume. -/
theorem norm_commutator_le_sum (hι : IsQuasiLocalAlgebra d ι) (h : A) {δ : V → ℝ}
    (hδ : ∀ (k : V) (b : VolumeOp d {k}), ‖b‖ ≤ 1 → ‖h * ι {k} b - ι {k} b * h‖ ≤ δ k)
    {Y : Finset V} (b : VolumeOp d Y) (hb : ‖b‖ ≤ 1) :
    ‖h * ι Y b - ι Y b * h‖ ≤ 2 * ∑ k ∈ Y, δ k := by
  obtain ⟨E, -, hE, -, hE'⟩ := exists_average hι Y
  obtain ⟨y, hy, hc⟩ : ∃ y, ‖h - y‖ ≤ ∑ k ∈ Y, δ k ∧
      ∀ k ∈ Y, ∀ b : VolumeOp d {k}, Commute y (ι {k} b) := ⟨E h, hE' h δ hδ, hE h⟩
  have h1 : h * ι Y b - ι Y b * h = (h - y) * ι Y b - ι Y b * (h - y) := by
    rw [sub_mul, mul_sub, (commute_volume hι hc b).eq]
    abel
  have h2 : ‖ι Y b‖ ≤ 1 := (hι.norm_apply Y b).trans_le hb
  have h3 : ‖(h - y) * ι Y b‖ ≤ ‖h - y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h2)
  have h4 : ‖ι Y b * (h - y)‖ ≤ ‖h - y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h2)
  rw [h1]
  linarith [norm_sub_le ((h - y) * ι Y b) (ι Y b * (h - y))]

/-- The commutator with an observable of norm at most one has at most twice the norm. -/
theorem norm_commutator_le (hι : IsQuasiLocalAlgebra d ι) (h : A) {Y : Finset V} (b : VolumeOp d Y)
    (hb : ‖b‖ ≤ 1) : ‖h * ι Y b - ι Y b * h‖ ≤ 2 * ‖h‖ := by
  have h2 : ‖ι Y b‖ ≤ 1 := (hι.norm_apply Y b).trans_le hb
  have h3 : ‖h * ι Y b‖ ≤ ‖h‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h2)
  have h4 : ‖ι Y b * h‖ ≤ ‖h‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h2)
  linarith [norm_sub_le (h * ι Y b) (ι Y b * h)]

variable [PseudoMetricSpace V]

/-- A function that decays faster than any power is eventually below every power of `1 + r`. -/
theorem eventually_le_inv_pow {u : ℝ → ℝ} (hu : SuperpolynomialDecay atTop id u) (n : ℕ) :
    ∀ᶠ r in atTop, u r ≤ ((1 + r) ^ n)⁻¹ := by
  have h := (hu n).eventually (gt_mem_nhds (show (0 : ℝ) < (2 ^ n)⁻¹ by positivity))
  filter_upwards [h, eventually_ge_atTop 1] with r h1 hr
  have h2 : (0 : ℝ) < (1 + r) ^ n := by positivity
  have h3 : (1 + r) ^ n ≤ 2 ^ n * r ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  rw [← one_div, le_div_iff₀ h2]
  by_cases hur : 0 ≤ u r
  · calc u r * (1 + r) ^ n ≤ u r * (2 ^ n * r ^ n) := mul_le_mul_of_nonneg_left h3 hur
      _ = 2 ^ n * (id r ^ n * u r) := by simp only [id]; ring
      _ ≤ 2 ^ n * (2 ^ n)⁻¹ := mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · nlinarith

/-- A nonnegative function that is eventually below a multiple of every power of `(1 + R)⁻¹` decays
faster than any power. -/
theorem superpolynomialDecay_of_eventually_le {f : ℝ → ℝ} (h0 : ∀ R, 0 ≤ f R)
    (h : ∀ n : ℕ, ∃ T, ∀ᶠ R in atTop, f R ≤ T * ((1 + R) ^ n)⁻¹) :
    SuperpolynomialDecay atTop id f := fun n => by
  obtain ⟨T, hT⟩ := h (n + 1)
  have hlim : Tendsto (fun R : ℝ => T * (1 + R)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
    simpa using this.const_mul T
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 0] with R hR
    exact mul_nonneg (pow_nonneg hR n) (h0 R)
  · filter_upwards [eventually_ge_atTop 0, hT] with R hR h1
    calc id R ^ n * f R ≤ (1 + R) ^ n * f R :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR (by simp) n) (h0 R)
      _ ≤ (1 + R) ^ n * (T * ((1 + R) ^ (n + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = T * (1 + R)⁻¹ := by
          have : (1 + R) ≠ 0 := by positivity
          rw [pow_succ]
          field_simp

omit [DecidableEq V] in
/-- If the number of sites in a ball grows at most like a power of the radius, the sums of a
function that decays faster than any power over the sites outside a ball of radius `R` decay faster
than any power of `R`. -/
theorem exists_sum_le {u : ℝ → ℝ} (hu : SuperpolynomialDecay atTop id u) (j : V) {m : ℕ}
    (hV : Summable fun k => ((1 + dist j k) ^ m)⁻¹) (n : ℕ) :
    ∃ T, ∀ᶠ R in atTop, ∀ Y : Finset V, (∀ k ∈ Y, R < dist j k) →
      ∑ k ∈ Y, u (dist j k) ≤ T * ((1 + R) ^ n)⁻¹ := by
  refine ⟨∑' k, ((1 + dist j k) ^ m)⁻¹, ?_⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (eventually_le_inv_pow hu (m + n))
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop R₀] with R hR hR1 Y hY
  calc ∑ k ∈ Y, u (dist j k)
      ≤ ∑ k ∈ Y, ((1 + dist j k) ^ m)⁻¹ * ((1 + R) ^ n)⁻¹ := by
        refine Finset.sum_le_sum fun k hk => (hR₀ _ (hR1.trans (hY k hk).le)).trans ?_
        rw [pow_add, mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
        linarith [hY k hk]
    _ = (∑ k ∈ Y, ((1 + dist j k) ^ m)⁻¹) * ((1 + R) ^ n)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' k, ((1 + dist j k) ^ m)⁻¹) * ((1 + R) ^ n)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact hV.sum_le_tsum Y fun k _ => by positivity

/-- A bound for the commutators with the observables of the sites at a positive distance `r` from
`j`, by the value at `r / 2` of a function that decays faster than any power, makes an element
quasi-local. -/
theorem isQuasiLocalAt_of_half (hι : IsQuasiLocalAlgebra d ι) (j : V) (h : A) {v : ℝ → ℝ}
    (hv : SuperpolynomialDecay atTop id v)
    (hb : ∀ (k : V) (b : VolumeOp d {k}), 0 < dist j k → ‖b‖ ≤ 1 →
      ‖h * ι {k} b - ι {k} b * h‖ ≤ v (dist j k / 2)) : IsQuasiLocalAt hι j h := by
  refine ⟨fun r => if 0 < r then v (r / 2) else 2 * ‖h‖, fun n => ?_, fun k b h1 => ?_⟩
  · have h2 : Tendsto (fun r : ℝ => r / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
    have h3 := ((hv n).comp h2).const_mul (2 ^ n)
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp only [Function.comp_apply, id, if_pos hr, div_pow]
    field_simp
  · simp only
    split_ifs with hr
    · exact hb k b hr h1
    · exact norm_commutator_le hι h b h1

/-- **Quasi-local elements nearly commute with far away regions.** If the number of sites in a ball
grows at most like a power of the radius, an element is quasi-local at `j` exactly when its
commutators with the observables, of norm at most one, of the finite volumes outside the ball of
radius `R` about `j` decay faster than any power of `R`. -/
theorem isQuasiLocalAt_iff_volume (hι : IsQuasiLocalAlgebra d ι) (j : V) {m : ℕ}
    (hV : Summable fun k => ((1 + dist j k) ^ m)⁻¹) (h : A) :
    IsQuasiLocalAt hι j h ↔ ∃ v : ℝ → ℝ, SuperpolynomialDecay atTop id v ∧
      ∀ (R : ℝ) (Y : Finset V) (b : VolumeOp d Y), (∀ k ∈ Y, R < dist j k) → ‖b‖ ≤ 1 →
        ‖h * ι Y b - ι Y b * h‖ ≤ v R := by
  constructor
  · rintro ⟨u, hu, hb⟩
    let S (R : ℝ) : Set ℝ := {x | ∃ (Y : Finset V) (b : VolumeOp d Y),
      (∀ k ∈ Y, R < dist j k) ∧ ‖b‖ ≤ 1 ∧ x = ‖h * ι Y b - ι Y b * h‖}
    have hS (R : ℝ) : BddAbove (S R) := ⟨2 * ‖h‖, by
      rintro x ⟨Y, b, -, h1, rfl⟩
      exact norm_commutator_le hι h b h1⟩
    have hne (R : ℝ) : (0 : ℝ) ∈ S R := ⟨∅, 0, by simp, by simp, by simp⟩
    refine ⟨fun R => sSup (S R), superpolynomialDecay_of_eventually_le
      (fun R => le_csSup (hS R) (hne R)) fun n => ?_,
      fun R Y b hY h1 => le_csSup (hS R) ⟨Y, b, hY, h1, rfl⟩⟩
    obtain ⟨T, hT⟩ := exists_sum_le hu j hV n
    refine ⟨2 * T, ?_⟩
    filter_upwards [hT] with R hR
    refine csSup_le ⟨0, hne R⟩ ?_
    rintro x ⟨Y, b, hY, h1, rfl⟩
    rw [mul_assoc]
    exact (norm_commutator_le_sum hι h hb b h1).trans
      (mul_le_mul_of_nonneg_left (hR Y hY) zero_le_two)
  · rintro ⟨v, hv, hb⟩
    exact isQuasiLocalAt_of_half hι j h hv fun k b hk h1 =>
      hb _ {k} b (by simpa using half_lt_self hk) h1

/-- **Quasi-local elements are almost local.** If the number of sites in a ball grows at most like a
power of the radius, an element is quasi-local at `j` exactly when the observables of the ball of
radius `R` about `j` approximate it up to an error that decays faster than any power of `R`. -/
theorem isQuasiLocalAt_iff_approx (hι : IsQuasiLocalAlgebra d ι) (j : V) {m : ℕ}
    (hV : Summable fun k => ((1 + dist j k) ^ m)⁻¹) (h : A) :
    IsQuasiLocalAt hι j h ↔ ∃ v : ℝ → ℝ, SuperpolynomialDecay atTop id v ∧
      ∀ R : ℝ, ∃ (Y : Finset V) (b : VolumeOp d Y), (∀ k ∈ Y, dist j k ≤ R) ∧
        ‖h - ι Y b‖ ≤ v R := by
  constructor
  · rintro ⟨u, hu, hb⟩
    let S (R : ℝ) : Set ℝ := {x | ∃ (Y : Finset V) (b : VolumeOp d Y),
      (∀ k ∈ Y, dist j k ≤ R) ∧ x = ‖h - ι Y b‖}
    have hS (R : ℝ) : BddBelow (S R) := ⟨0, by
      rintro x ⟨Y, b, -, rfl⟩
      exact norm_nonneg _⟩
    have hne (R : ℝ) : (S R).Nonempty := ⟨_, ∅, 0, by simp, rfl⟩
    have h0 (R : ℝ) : 0 ≤ sInf (S R) := le_csInf (hne R) (by
      rintro x ⟨Y, b, -, rfl⟩
      exact norm_nonneg _)
    have hexp : SuperpolynomialDecay atTop id fun R : ℝ => Real.exp (-R) := fun n => by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    refine ⟨(fun R => sInf (S R)) + fun R => Real.exp (-R), SuperpolynomialDecay.add
      (superpolynomialDecay_of_eventually_le h0 fun n => ?_) hexp, fun R => ?_⟩
    · obtain ⟨T, hT⟩ := exists_sum_le hu j hV n
      refine ⟨T, ?_⟩
      filter_upwards [hT] with R hR
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨x, hx, hx'⟩ := Metric.mem_closure_iff.1 (hι.dense h) ε hε
      obtain ⟨Z, a, rfl⟩ := Set.mem_iUnion.1 hx
      obtain ⟨E, h1, -, h3, h4⟩ := exists_average hι (Z.filter fun k => R < dist j k)
      obtain ⟨c, hc⟩ := h3 Z a
      refine (csInf_le (hS R) ⟨_, c, fun k hk => ?_, rfl⟩).trans ?_
      · rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hk
        exact hk.2 hk.1
      · rw [hc]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (E h) _).trans (add_le_add ?_ ?_)
        · exact (h4 h _ hb).trans (hR _ fun k hk => (Finset.mem_filter.1 hk).2)
        · exact (h1 _ _).trans (by rw [← dist_eq_norm]; exact hx'.le)
    · obtain ⟨x, ⟨Y, b, hY, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (hne R)
        (lt_add_of_pos_right (sInf (S R)) (Real.exp_pos (-R)))
      exact ⟨Y, b, hY, hx.le⟩
  · rintro ⟨v, hv, hb⟩
    refine isQuasiLocalAt_of_half hι j h (hv.const_mul 2) fun k b hk h1 => ?_
    obtain ⟨Y, c, hY, hc⟩ := hb (dist j k / 2)
    have hkY : k ∉ Y := fun hkY => absurd (hY k hkY) (not_le.2 (half_lt_self hk))
    have hcomm : Commute (ι Y c) (ι {k} b) :=
      hι.commute_apply (Finset.disjoint_singleton_right.2 hkY) c b
    have h2 : h * ι {k} b - ι {k} b * h =
        (h - ι Y c) * ι {k} b - ι {k} b * (h - ι Y c) := by
      rw [sub_mul, mul_sub, hcomm.eq]
      abel
    rw [h2]
    exact (norm_commutator_le hι _ b h1).trans (mul_le_mul_of_nonneg_left hc zero_le_two)

end Region

end Published.QuantumLattice
