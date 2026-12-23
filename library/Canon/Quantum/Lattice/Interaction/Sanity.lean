import Canon.Quantum.Lattice.Interaction
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.LocalOpOnApply
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Tests for interactions of quantum lattice systems

* Volumes: the algebra has dimension `(∏ d x)²`, multiplicative on disjoint volumes, non-trivial when
  no local space is zero; the star is the adjoint and the norm a C*-norm.
* Inclusions: `A ↦ A ⊗ 1` is a unital star homomorphism, isometric when no local space is zero,
  and `(A ⊗ 1)(1 ⊗ B) = A ⊗ B` for disjoint volumes.
* Hamiltonians: each term inside the volume counts once; self-adjoint terms give a self-adjoint
  Hamiltonian, bounded by the terms at each site; every family of Hamiltonians comes from an
  interaction; the Heisenberg chain of three qubits.
-/

namespace Quantum.Lattice.InteractionSanity

open scoped CStarAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- A sum of self-adjoint elements is self-adjoint. -/
theorem isSelfAdjoint_sum_of {A ι : Type*} [NonUnitalSemiring A] [StarRing A] {f : ι → A}
    (s : Finset ι) (h : ∀ i ∈ s, IsSelfAdjoint (f i)) : IsSelfAdjoint (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero A) h

/-- The matrix of an operator of a volume in the basis of configurations. -/
noncomputable abbrev mat {Λ : Finset V} (A : VolumeOp d Λ) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A

/-- The dimension of the algebra of a volume is the square of the product of the local ones. -/
theorem finrank_volumeOp (Λ : Finset V) :
    Module.finrank ℂ (VolumeOp d Λ) = (∏ x : Λ, d x) ^ 2 := by
  rw [sq, LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap.symm,
    Module.finrank_linearMap, finrank_euclideanSpace, Fintype.card_pi]
  simp

/-- The matrix of an included operator: the matrix of the operator on the sites of `X`, times
that of the identity on the others. -/
theorem matrix_includeOp {X Λ : Finset V} (h : X ⊆ Λ) (A : VolumeOp d X)
    (a b : ∀ x : Λ, Fin (d x)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (includeOp h A) a b =
      if ∀ i : Λ, (i : V) ∉ X → a i = b i then
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A (fun i => a ⟨i, h i.2⟩) fun i => b ⟨i, h i.2⟩
      else 0 := by
  rw [includeOp, localOpOn, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  refine if_congr ⟨fun h' i hi => h' i (by simpa using hi), fun h' i hi => h' i (by simpa using hi)⟩
    rfl rfl

/-- The same in the notation `mat`. -/
theorem mat_includeOp {X Λ : Finset V} (h : X ⊆ Λ) (A : VolumeOp d X) (a b : ∀ x : Λ, Fin (d x)) :
    mat (includeOp h A) a b =
      if ∀ i : Λ, (i : V) ∉ X → a i = b i then
        mat A (fun i => a ⟨i, h i.2⟩) fun i => b ⟨i, h i.2⟩
      else 0 :=
  matrix_includeOp h A a b

/-- Including a volume in itself changes nothing. -/
theorem includeOp_self {X : Finset V} (h : X ⊆ X) (A : VolumeOp d X) : includeOp h A = A := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun a b => ?_)
  rw [matrix_includeOp, if_pos fun i hi => absurd i.2 hi]

omit [DecidableEq V] in
/-- Over a site with the zero space the algebra is trivial. -/
theorem subsingleton_volumeOp {Λ : Finset V} {x : V} (hx : x ∈ Λ) (h : d x = 0) :
    Subsingleton (VolumeOp d Λ) := by
  have : IsEmpty (∀ y : Λ, Fin (d y)) := ⟨fun a => Fin.elim0 (h ▸ a ⟨x, hx⟩)⟩
  exact ⟨fun A B => ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩

/-- A qubit and a qutrit together have the algebra of the operators on six states. -/
theorem finrank_qubit_qutrit :
    Module.finrank ℂ (VolumeOp (fun b : Bool => cond b 3 2) Finset.univ) = 36 := by
  rw [finrank_volumeOp, Finset.prod_coe_sort Finset.univ fun b : Bool => cond b 3 2]
  rfl

/-- The empty volume has the scalars. -/
theorem finrank_volumeOp_empty : Module.finrank ℂ (VolumeOp d (∅ : Finset V)) = 1 := by
  rw [finrank_volumeOp]; simp

/-- Disjoint volumes multiply: the space of their union is the tensor product. -/
theorem finrank_volumeOp_union {X Y : Finset V} (h : Disjoint X Y) :
    Module.finrank ℂ (VolumeOp d (X ∪ Y)) =
      Module.finrank ℂ (VolumeOp d X) * Module.finrank ℂ (VolumeOp d Y) := by
  rw [finrank_volumeOp, finrank_volumeOp, finrank_volumeOp, Finset.prod_coe_sort (X ∪ Y) d,
    Finset.prod_coe_sort X d, Finset.prod_coe_sort Y d, Finset.prod_union h, mul_pow]

/-- Where no local space is zero, as in the source, the algebra is not trivial. -/
theorem nontrivial_volumeOp {Λ : Finset V} (hd : ∀ x ∈ Λ, 1 ≤ d x) :
    Nontrivial (VolumeOp d Λ) := by
  refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
  rw [finrank_volumeOp]
  exact pow_pos (Finset.prod_pos fun (x : Λ) _ => hd x x.2) 2

/-- The star is the adjoint: its matrix is the conjugate transpose. -/
theorem mat_star {Λ : Finset V} (A : VolumeOp d Λ) (a b : ∀ x : Λ, Fin (d x)) :
    mat (star A) a b = star (mat A b a) := by
  simp [mat, map_star, Matrix.star_apply]

/-- The norm is a C*-norm. -/
theorem norm_star_mul_self {Λ : Finset V} (A : VolumeOp d Λ) : ‖star A * A‖ = ‖A‖ * ‖A‖ :=
  CStarRing.norm_star_mul_self (x := A)

/-- The identity goes to the identity. -/
theorem includeOp_one {X Λ : Finset V} (h : X ⊆ Λ) :
    includeOp h (1 : VolumeOp d X) = 1 := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun a b => ?_)
  rw [matrix_includeOp, map_one, map_one]
  simp only [Matrix.one_apply, funext_iff, ← ite_and]
  exact if_congr ⟨fun h' i => if hi : (i : V) ∈ X then h'.2 ⟨i, hi⟩ else h'.1 i hi,
    fun h' => ⟨fun i _ => h' i, fun i => h' ⟨i, h i.2⟩⟩⟩ rfl rfl

/-- Including in two steps is including at once. -/
theorem includeOp_includeOp {X Y Λ : Finset V} (h : X ⊆ Y) (h' : Y ⊆ Λ) (A : VolumeOp d X) :
    includeOp h' (includeOp h A) = includeOp (h.trans h') A := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun a b => ?_)
  rw [matrix_includeOp, matrix_includeOp, matrix_includeOp, ← ite_and]
  refine if_congr ⟨fun hh i hi => ?_, fun hh => ⟨fun i hi => hh i fun hx => hi (h hx),
    fun j hj => hh ⟨j, h' j.2⟩ hj⟩⟩ rfl rfl
  by_cases hy : (i : V) ∈ Y
  · exact hh.2 ⟨i, hy⟩ hi
  · exact hh.1 i hy

/-- The inclusion is multiplicative. -/
theorem includeOp_mul {X Λ : Finset V} (h : X ⊆ Λ) (A B : VolumeOp d X) :
    includeOp h (A * B) = includeOp h A * includeOp h B := by
  simp only [← includeHom_apply, map_mul]

/-- The inclusion commutes with the adjoint. -/
theorem includeOp_star {X Λ : Finset V} (h : X ⊆ Λ) (A : VolumeOp d X) :
    includeOp h (star A) = star (includeOp h A) := by
  simp only [← includeHom_apply, map_star]

/-- The inclusion is linear. -/
theorem includeOp_add_smul {X Λ : Finset V} (h : X ⊆ Λ) (c : ℂ) (A B : VolumeOp d X) :
    includeOp h (A + c • B) = includeOp h A + c • includeOp h B := by
  simp only [← includeHom_apply, map_add, map_smul]

/-- Where no local space is zero the inclusion is injective: the smaller algebra is a subalgebra
of the larger. -/
theorem includeOp_injective (hd : ∀ x, 0 < d x) {X Λ : Finset V} (h : X ⊆ Λ) :
    Function.Injective (includeOp (d := d) h) := by
  intro a b hab
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun u v => ?_)
  let e : (∀ x : X, Fin (d x)) → ∀ x : Λ, Fin (d x) := fun w x =>
    if hx : (x : V) ∈ X then w ⟨x, hx⟩ else ⟨0, hd x⟩
  have he : ∀ w, (fun i : X => e w ⟨i, h i.2⟩) = w := fun w => funext fun i => dif_pos i.2
  have hm : ∀ O : VolumeOp d X, mat (includeOp h O) (e u) (e v) = mat O u v := fun O => by
    rw [mat_includeOp, if_pos fun i hi => by simp [e, hi], he u, he v]
  show mat a u v = mat b u v
  rw [← hm a, ← hm b, hab]

/-- The identification keeps norms. -/
theorem norm_includeOp (hd : ∀ x, 0 < d x) {X Λ : Finset V} (h : X ⊆ Λ) (A : VolumeOp d X) :
    ‖includeOp h A‖ = ‖A‖ := by
  rw [← includeHom_apply]
  exact NonUnitalStarAlgHom.norm_map (includeHom h)
    (fun a b hab => includeOp_injective hd h (by simpa using hab)) A

/-- A site with the zero space outside the smaller volume spoils the identification. -/
theorem not_injective_includeOp_zero {X Λ : Finset V} (h : X ⊆ Λ) {x : V} (hx : x ∈ Λ)
    (hd : d x = 0) (hX : ∀ y ∈ X, 1 ≤ d y) : ¬ Function.Injective (includeOp (d := d) h) := by
  intro hi
  have : IsEmpty (∀ y : Λ, Fin (d y)) := ⟨fun a => Fin.elim0 (hd ▸ a ⟨x, hx⟩)⟩
  have := nontrivial_volumeOp (d := d) hX
  exact zero_ne_one (hi (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _) :
    (0 : VolumeOp d X) = 1)

/-- Operators of disjoint volumes commute. -/
theorem commute_includeOp {X Y Λ : Finset V} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (h : Disjoint X Y)
    (A : VolumeOp d X) (B : VolumeOp d Y) : Commute (includeOp hX A) (includeOp hY B) :=
  (isLocalNet_volumeNet Λ).commute h _ (includeOp_mem_volumeNet hX A) _
    (includeOp_mem_volumeNet hY B)

/-- For disjoint volumes `(A ⊗ 1)(1 ⊗ B) = A ⊗ B`: the matrix is the product of the two, times
the identity on the sites outside both. -/
theorem matrix_includeOp_mul_includeOp {X Y Λ : Finset V} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (h : Disjoint X Y) (A : VolumeOp d X) (B : VolumeOp d Y) (a b : ∀ x : Λ, Fin (d x)) :
    mat (includeOp hX A * includeOp hY B) a b =
      if (∀ i : Λ, (i : V) ∉ X → (i : V) ∉ Y → a i = b i) then
        mat A (fun i : X => a ⟨i, hX i.2⟩) (fun i : X => b ⟨i, hX i.2⟩) *
          mat B (fun i : Y => a ⟨i, hY i.2⟩) (fun i : Y => b ⟨i, hY i.2⟩)
      else 0 := by
  let c : ∀ x : Λ, Fin (d x) := fun i => if (i : V) ∈ X then b i else a i
  rw [mat, map_mul, Matrix.mul_apply, Finset.sum_eq_single c]
  · show mat (includeOp hX A) a c * mat (includeOp hY B) c b = _
    rw [mat_includeOp, mat_includeOp, if_pos fun i hi => by simp [c, hi]]
    have hcX : (fun i : X => c ⟨i, hX i.2⟩) = fun i : X => b ⟨i, hX i.2⟩ :=
      funext fun i => if_pos i.2
    have hcY : (fun i : Y => c ⟨i, hY i.2⟩) = fun i : Y => a ⟨i, hY i.2⟩ :=
      funext fun i => if_neg fun hi => Finset.disjoint_left.1 h hi i.2
    rw [hcX, hcY, mul_ite, mul_zero]
    refine if_congr ⟨fun h' i hi hi' => ?_, fun h' i hi => ?_⟩ rfl rfl
    · simpa [c, hi] using h' i hi'
    · by_cases hi' : (i : V) ∈ X
      · simp [c, hi']
      · simpa [c, hi'] using h' i hi' hi
  · intro e _ he
    show mat (includeOp hX A) a e * mat (includeOp hY B) e b = 0
    rw [mat_includeOp, mat_includeOp]
    split_ifs with h1 h2
    · refine absurd (funext fun i => ?_) he
      by_cases hi : (i : V) ∈ X
      · simp only [c, if_pos hi]; exact h2 i (Finset.disjoint_left.1 h hi)
      · simp only [c, if_neg hi]; exact (h1 i hi).symm
    all_goals simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The two sites and qubits of the examples. -/
abbrev Two (_ : Bool) : ℕ := 2

/-- The raising matrix on the qubit `false`, sending the state `0` to the state `1`. -/
noncomputable def raise : VolumeOp Two {false} :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun a b =>
    if a ⟨false, by simp⟩ = 1 ∧ b ⟨false, by simp⟩ = 0 then 1 else 0)

/-- On two qubits `raise ⊗ 1` sends `00` to `10` and `01` to `11`, and not `10` to `00`. -/
theorem includeOp_raise :
    let M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (includeOp (Finset.subset_univ {false}) raise)
    M (fun i => cond i.1 0 1) (fun _ => 0) = 1 ∧ M (fun _ => 1) (fun i => cond i.1 1 0) = 1 ∧
      M (fun _ => 0) (fun i => cond i.1 0 1) = 0 ∧ M (fun i => cond i.1 1 1) (fun _ => 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [matrix_includeOp, raise, StarAlgEquiv.symm_apply_apply, Matrix.of_apply] <;>
    simp

/-- An operator of the qubit `false` that flips it is no operator of the qubit `true`. -/
theorem includeOp_raise_notMem_range :
    includeOp (Finset.subset_univ {false}) raise ∉
      Set.range (includeOp (d := Two) (Finset.subset_univ {true})) := by
  rintro ⟨A, hA⟩
  have h := congrArg (fun O => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O
    (fun i => cond i.1 0 1) fun _ => 0) hA
  simp only [includeOp_raise.1, matrix_includeOp] at h
  simp at h

/-- Two sites: the Hamiltonian is the constant, the two on-site terms and the bond, each on its
own factor. -/
theorem matrix_volumeHamiltonian_pair (c u v w : ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (volumeHamiltonian (d := Two)
      (fun X => (if X = ∅ then c else if X = {false} then u else if X = {true} then v else w) •
        (1 : VolumeOp Two X)) Finset.univ) (fun _ => 0) (fun _ => 0) = c + u + v + w := by
  have h : (Finset.univ : Finset Bool).powerset = {∅, {false}, {true}, Finset.univ} := by decide
  simp only [volumeHamiltonian, map_sum, Matrix.sum_apply, matrix_includeOp, map_smul, map_one,
    Matrix.smul_apply, Matrix.one_apply_eq, implies_true, if_true, smul_eq_mul, mul_one]
  rw [Finset.sum_coe_sort Finset.univ.powerset fun X =>
    if X = ∅ then c else if X = {false} then u else if X = {true} then v else w, h]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, if_pos rfl, if_neg (by decide), if_pos rfl, if_neg (by decide),
    if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  ring

/-- The Hamiltonian of the empty volume is the term of the empty set. -/
theorem volumeHamiltonian_empty (Φ : ∀ X : Finset V, VolumeOp d X) :
    volumeHamiltonian Φ ∅ = Φ ∅ := by
  rw [volumeHamiltonian, Finset.sum_eq_single ⟨∅, by simp⟩]
  · exact includeOp_self _ _
  · intro X _ hX
    exact absurd (Subtype.ext (Finset.subset_empty.1 (Finset.mem_powerset.1 X.2))) hX
  · exact fun h => absurd (Finset.mem_univ _) h

/-- An interaction with a single term, that of the whole volume, has that term as Hamiltonian. -/
theorem volumeHamiltonian_single (Λ : Finset V) (a : VolumeOp d Λ) :
    volumeHamiltonian (fun X => if h : X = Λ then h ▸ a else 0) Λ = a := by
  rw [volumeHamiltonian, Finset.sum_eq_single ⟨Λ, by simp⟩]
  · rw [dif_pos rfl]
    exact includeOp_self _ _
  · intro X _ hX
    rw [dif_neg fun h => hX (Subtype.ext h)]
    refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun a b => ?_)
    simp [matrix_includeOp]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Each subset counts once: the interaction with term `1` everywhere has the Hamiltonian
`2 ^ #Λ`. -/
theorem volumeHamiltonian_one (Λ : Finset V) :
    volumeHamiltonian (d := d) (fun _ => 1) Λ = (2 ^ Λ.card : ℕ) • (1 : VolumeOp d Λ) := by
  simp [volumeHamiltonian, includeOp_one]

/-- Self-adjoint terms give a self-adjoint Hamiltonian. -/
theorem isSelfAdjoint_volumeHamiltonian {Φ : ∀ X : Finset V, VolumeOp d X}
    (hΦ : ∀ X, IsSelfAdjoint (Φ X)) (Λ : Finset V) : IsSelfAdjoint (volumeHamiltonian Φ Λ) := by
  refine isSelfAdjoint_sum_of _ fun X _ => ?_
  rw [← includeHom_apply]
  exact (hΦ X.1).map _

/-- The norm is at most the sum of the norms of the terms in the volume. -/
theorem norm_volumeHamiltonian_le (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : Finset V) :
    ‖volumeHamiltonian Φ Λ‖ ≤ ∑ X ∈ Λ.powerset, ‖Φ X‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_coe_sort Λ.powerset fun X => ‖Φ X‖]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [← includeHom_apply]
  exact NonUnitalStarAlgHom.norm_apply_le (includeHom _) _

/-- With terms of total norm at most `C` at each site the Hamiltonian grows like the volume. -/
theorem norm_volumeHamiltonian_le_card {Φ : ∀ X : Finset V, VolumeOp d X} (h0 : Φ ∅ = 0)
    {Λ : Finset V} {C : ℝ} (hC : ∀ x ∈ Λ, ∑ X ∈ Λ.powerset with x ∈ X, ‖Φ X‖ ≤ C) :
    ‖volumeHamiltonian Φ Λ‖ ≤ C * Λ.card := by
  refine (norm_volumeHamiltonian_le Φ Λ).trans ?_
  calc ∑ X ∈ Λ.powerset, ‖Φ X‖ ≤ ∑ X ∈ Λ.powerset, ∑ x ∈ Λ, if x ∈ X then ‖Φ X‖ else 0 := by
        refine Finset.sum_le_sum fun X hX => ?_
        rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · simp [h0]
        · refine le_trans ?_ (Finset.single_le_sum (fun y _ => by positivity)
            (Finset.mem_powerset.1 hX hx))
          rw [if_pos hx]
    _ = ∑ x ∈ Λ, ∑ X ∈ Λ.powerset with x ∈ X, ‖Φ X‖ := by
        rw [Finset.sum_comm]; simp only [Finset.sum_filter]
    _ ≤ ∑ _x ∈ Λ, C := Finset.sum_le_sum hC
    _ = C * Λ.card := by simp [mul_comm]

/-- The interaction whose Hamiltonians are a given family, by recursion on the volume. -/
noncomputable def interactionOf (H : ∀ Λ : Finset V, VolumeOp d Λ) (Λ : Finset V) : VolumeOp d Λ :=
  Finset.strongInduction (p := fun X => VolumeOp d X) (fun Y Φ => H Y - ∑ X : Y.ssubsets,
    includeOp (Finset.mem_ssubsets.1 X.2).subset (Φ X.1 (Finset.mem_ssubsets.1 X.2))) Λ

/-- Every family of Hamiltonians of the finite volumes, the source's `H_Λ(0)` added or not, is that
of an interaction. -/
theorem volumeHamiltonian_interactionOf (H : ∀ Λ : Finset V, VolumeOp d Λ) (Λ : Finset V) :
    volumeHamiltonian (interactionOf H) Λ = H Λ := by
  have he : interactionOf H Λ = H Λ - ∑ X : Λ.ssubsets,
      includeOp (Finset.mem_ssubsets.1 X.2).subset (interactionOf H X.1) := by
    rw [interactionOf, Finset.strongInduction_eq]; rfl
  rw [volumeHamiltonian, ← Finset.add_sum_erase _ _ (Finset.mem_univ
    (⟨Λ, Finset.mem_powerset_self Λ⟩ : Λ.powerset))]
  rw [includeOp_self, he, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine Finset.sum_bij' (fun X hX => ⟨X.1, Finset.mem_ssubsets.2 ?_⟩)
    (fun X _ => ⟨X.1, Finset.mem_powerset.2 (Finset.mem_ssubsets.1 X.2).subset⟩) ?_ ?_ ?_ ?_ ?_
  · exact ssubset_of_subset_of_ne (Finset.mem_powerset.1 X.2)
      fun hh => (Finset.ne_of_mem_erase hX) (Subtype.ext hh)
  · exact fun X _ => Finset.mem_univ _
  · exact fun X _ => Finset.mem_erase.2
      ⟨fun hh => (Finset.mem_ssubsets.1 X.2).ne (congrArg Subtype.val hh), Finset.mem_univ _⟩
  · exact fun X _ => rfl
  · exact fun X _ => rfl
  · exact fun X _ => rfl

/-- A one-site operator of qubits. -/
noncomputable def site {W : Type*} [DecidableEq W] (x : W) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    VolumeOp (fun _ : W => 2) {x} :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun a b =>
    M (a ⟨x, Finset.mem_singleton_self x⟩) (b ⟨x, Finset.mem_singleton_self x⟩))

/-- The three Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Heisenberg interaction of three qubits in a row: `XX + YY + ZZ` on each of the two bonds. -/
noncomputable def heisenberg (X : Finset (Fin 3)) : VolumeOp (fun _ => 2) X :=
  ∑ i : Fin 2, if h : ({i.castSucc, i.succ} : Finset (Fin 3)) = X then
    ∑ p, includeOp (show {i.castSucc} ⊆ X by subst h; simp) (site i.castSucc (pauli p)) *
      includeOp (show {i.succ} ⊆ X by subst h; simp) (site i.succ (pauli p))
  else 0

/-- Its terms are self-adjoint. -/
theorem isSelfAdjoint_heisenberg (X : Finset (Fin 3)) : IsSelfAdjoint (heisenberg X) := by
  have hp : ∀ x p, IsSelfAdjoint (site (W := Fin 3) x (pauli p)) := fun x p => by
    refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun a b => ?_)
    rw [map_star, Matrix.star_apply, site, StarAlgEquiv.symm_apply_apply, Matrix.of_apply,
      Matrix.of_apply]
    generalize a ⟨x, Finset.mem_singleton_self x⟩ = i
    generalize b ⟨x, Finset.mem_singleton_self x⟩ = j
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [pauli]
  refine isSelfAdjoint_sum_of _ fun i _ => ?_
  split_ifs
  · refine isSelfAdjoint_sum_of _ fun p _ => ?_
    rw [IsSelfAdjoint, star_mul, ← includeOp_star, ← includeOp_star, (hp _ p).star_eq,
      (hp _ p).star_eq]
    exact (commute_includeOp _ _ (Finset.disjoint_singleton.2 (by
      intro he; exact (Fin.castSucc_lt_succ (i := i)).ne he.symm)) _ _).eq
  · exact IsSelfAdjoint.zero _

/-- The Hamiltonian of the chain is the sum over the two bonds. -/
theorem volumeHamiltonian_heisenberg :
    volumeHamiltonian heisenberg Finset.univ =
      ∑ i : Fin 2, ∑ p, includeOp (Finset.subset_univ {i.castSucc}) (site i.castSucc (pauli p)) *
        includeOp (Finset.subset_univ {i.succ}) (site i.succ (pauli p)) := by
  simp only [volumeHamiltonian, heisenberg, ← includeHom_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (⟨{i.castSucc, i.succ}, Finset.mem_powerset.2 (Finset.subset_univ _)⟩ :
    (Finset.univ : Finset (Fin 3)).powerset)]
  · rw [dif_pos rfl, map_sum]
    simp only [map_mul, includeHom_apply, includeOp_includeOp]
  · intro X _ hX
    rw [dif_neg fun h => hX (Subtype.ext h.symm), map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The matrix of a one-site operator. -/
theorem matrix_site {W : Type*} [DecidableEq W] (x : W) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : ∀ _ : ({x} : Finset W), Fin 2) :
    mat (site x M) a b =
      M (a ⟨x, Finset.mem_singleton_self x⟩) (b ⟨x, Finset.mem_singleton_self x⟩) := by
  rw [mat, site, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]

/-- The matrix of a two-site product. -/
theorem matrix_site_mul_site {W : Type*} [DecidableEq W] {Λ : Finset W} {x y : W} (hx : {x} ⊆ Λ)
    (hy : {y} ⊆ Λ) (hxy : x ≠ y) (M N : Matrix (Fin 2) (Fin 2) ℂ) (a b : ∀ _ : Λ, Fin 2) :
    mat (includeOp hx (site x M) * includeOp hy (site y N)) a b =
      if (∀ i : Λ, (i : W) ≠ x → (i : W) ≠ y → a i = b i) then
        M (a ⟨x, Finset.singleton_subset_iff.1 hx⟩) (b ⟨x, Finset.singleton_subset_iff.1 hx⟩) *
          N (a ⟨y, Finset.singleton_subset_iff.1 hy⟩) (b ⟨y, Finset.singleton_subset_iff.1 hy⟩)
      else 0 := by
  rw [matrix_includeOp_mul_includeOp hx hy (Finset.disjoint_singleton.2 hxy), matrix_site,
    matrix_site]
  simp only [Finset.mem_singleton]

/-- A configuration of the three qubits. -/
def conf (a : Fin 3 → Fin 2) : ∀ _ : (Finset.univ : Finset (Fin 3)), Fin 2 := fun i => a i

/-- The chain counts both bonds on their own sites: energy `2` for parallel spins, `-2` for `010`,
exchange `2` between neighbours and none between the ends. -/
theorem matrix_heisenberg :
    let M := mat (volumeHamiltonian heisenberg Finset.univ)
    M (conf ![0, 0, 0]) (conf ![0, 0, 0]) = 2 ∧ M (conf ![0, 1, 0]) (conf ![0, 1, 0]) = -2 ∧
      M (conf ![0, 1, 0]) (conf ![1, 0, 0]) = 2 ∧ M (conf ![0, 0, 1]) (conf ![1, 0, 0]) = 0 ∧
      M (conf ![1, 1, 0]) (conf ![0, 0, 0]) = 0 := by
  have key : ∀ a b : Fin 3 → Fin 2,
      mat (volumeHamiltonian heisenberg Finset.univ) (conf a) (conf b) =
        ∑ i : Fin 2, ∑ p, if (∀ j : Fin 3, j ≠ i.castSucc → j ≠ i.succ → a j = b j) then
          pauli p (a i.castSucc) (b i.castSucc) * pauli p (a i.succ) (b i.succ) else 0 := by
    intro a b
    rw [mat, volumeHamiltonian_heisenberg]
    simp only [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    refine (matrix_site_mul_site _ _ (Fin.castSucc_lt_succ (i := i)).ne _ _ _ _).trans ?_
    exact if_congr ⟨fun h j => h ⟨j, Finset.mem_univ j⟩, fun h j => h j.1⟩ rfl rfl
  simp only [key, Fin.sum_univ_two, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [pauli, Fin.forall_fin_succ] <;> norm_num

end Quantum.Lattice.InteractionSanity
