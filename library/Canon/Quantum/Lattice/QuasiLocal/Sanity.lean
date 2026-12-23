import Canon.Quantum.Lattice.QuasiLocal
import Canon.Lemmas.Quantum.Lattice.FiniteVolumeFlow
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.LimitStateExistence
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Mathlib.Algebra.Star.Prod
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Tests for quasi-local algebras, their states and their ground states

* Quasi-local algebras: the qubit chain on `ℤ` has one; on finitely many sites the algebra of all
  the sites is one; the embeddings are isometric and those of disjoint volumes commute; a
  non-injective family, a family that does not commute with `a ↦ a ⊗ 1` and a family whose union is
  not dense fail.
* States: on `ℂ × ℂ` they are exactly the mixtures with a weight in `[0, 1]`; the diagonal entries of
  operators on two qubits are states.
* Limit states: for two qubits along a constant, an alternating and an eventually constant interval,
  the whole line and the empty set; they exist; value one on a spectral projection is being a
  mixture of vectors with energy in the set, and every such mixture extends to the algebra; over
  countably many sites sequences give every weak-* cluster point.
* Ground states: on two qubits the state of least energy is one and the other configurations are
  not; small volumes are not asked; a constant energy changes nothing; without interaction every
  state is one; a term that is not self-adjoint has none; on `ℤ ^ ν` the commutators of a finite
  range interaction converge and it has a ground state.
-/

namespace Quantum.Lattice.QuasiLocalSanity

open Filter Topology ComplexOrder
open CStarAlgebra (IsState)

/-! ### Quasi-local algebras -/

section algebra

/-- The chain of qubits indexed by the integers has a quasi-local algebra. -/
theorem exists_qubit_chain : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A),
    IsQuasiLocalAlgebra (fun _ : ℤ => 2) ι :=
  exists_isQuasiLocalAlgebra _ fun _ => one_le_two

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- Operators with the same image `⊗ 1` are equal when no local space is zero. -/
theorem includeOp_injective (hd : ∀ x, 0 < d x) {X Λ : Finset V} (h : X ⊆ Λ) :
    Function.Injective (includeOp (d := d) h) := by
  intro a b hab
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun u v => ?_)
  let e : (∀ x : X, Fin (d x)) → ∀ x : Λ, Fin (d x) := fun w x =>
    if hx : (x : V) ∈ X then w ⟨x, hx⟩ else ⟨0, hd x⟩
  have he : ∀ w, (fun i : X => e w ⟨i, h i.2⟩) = w := fun w => funext fun i => dif_pos i.2
  have hm : ∀ O : VolumeOp d X,
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (includeOp h O) (e u) (e v) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O u v := fun O => by
    rw [includeOp, localOpOn, StarAlgEquiv.symm_apply_apply, Matrix.of_apply,
      if_pos fun i hi => ?_, Matrix.of_apply]
    · exact congrArg₂ _ (he u) (he v)
    · have hi' : (i : V) ∉ X := by simpa using hi
      simp [e, hi']
  rw [← hm a, ← hm b, hab]

/-- The embeddings into the algebra of all the sites. -/
noncomputable abbrev intoAll [Fintype V] (X : Finset V) :
    VolumeOp d X →⋆ₐ[ℂ] VolumeOp d (Finset.univ : Finset V) :=
  includeHom (Finset.subset_univ X)

/-- Including in two steps is including at once. -/
theorem includeOp_includeOp {X Y Λ : Finset V} (h : X ⊆ Y) (h' : Y ⊆ Λ) (a : VolumeOp d X) :
    includeOp h' (includeOp h a) = includeOp (h.trans h') a := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun u v => ?_)
  simp only [includeOp, localOpOn, StarAlgEquiv.symm_apply_apply, Matrix.of_apply,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← ite_and]
  refine if_congr ⟨fun hh i hi => ?_, fun hh => ⟨fun i hi => hh i fun hx => hi (h hx),
    fun j hj => hh ⟨j, h' j.2⟩ hj⟩⟩ rfl rfl
  by_cases hy : (i : V) ∈ Y
  · exact hh.2 ⟨i, hy⟩ hi
  · exact hh.1 i hy

/-- Including a volume in itself changes nothing. -/
theorem includeOp_self {X : Finset V} (h : X ⊆ X) (a : VolumeOp d X) : includeOp h a = a := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun u v => ?_)
  simp [includeOp, localOpOn]
  rfl

/-- The volume of all the sites goes to itself. -/
theorem intoAll_univ [Fintype V] (a : VolumeOp d (Finset.univ : Finset V)) :
    intoAll Finset.univ a = a := by
  rw [intoAll, includeHom_apply, includeOp_self]

/-- On finitely many sites, none with the zero space, the algebra of all the sites is the
quasi-local algebra. -/
theorem isQuasiLocalAlgebra_intoAll [Fintype V] (hd : ∀ x, 0 < d x) :
    IsQuasiLocalAlgebra d (intoAll (d := d)) := by
  refine ⟨fun X a b hab => includeOp_injective hd _ (by simpa using hab), fun h a => ?_, ?_⟩
  · simp only [intoAll, includeHom_apply, includeOp_includeOp]
  · refine Dense.mono ?_ dense_univ
    intro x _
    exact Set.mem_iUnion.2 ⟨Finset.univ, x, intoAll_univ x⟩

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The embeddings keep norms, as the completion of the union requires. -/
theorem norm_apply (h : IsQuasiLocalAlgebra d ι) (X : Finset V) (a : VolumeOp d X) :
    ‖ι X a‖ = ‖a‖ :=
  h.norm_apply X a

/-- Observables of disjoint volumes commute. -/
theorem commute_of_disjoint (h : IsQuasiLocalAlgebra d ι) {X Y : Finset V} (hXY : Disjoint X Y)
    (a : VolumeOp d X) (b : VolumeOp d Y) : Commute (ι X a) (ι Y b) :=
  h.commute_apply hXY a b

/-- The algebra of a larger volume holds those of the smaller ones. -/
theorem range_mono (h : IsQuasiLocalAlgebra d ι) {X Λ : Finset V} (hX : X ⊆ Λ) :
    Set.range (ι X) ⊆ Set.range (ι Λ) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨includeOp hX a, h.apply_includeOp hX a⟩

/-- The local spaces of a quasi-local algebra are not zero, the source's standing hypothesis. -/
theorem one_le_of_isQuasiLocalAlgebra (h : IsQuasiLocalAlgebra d ι) (x : V) : 1 ≤ d x := by
  by_contra hx
  have hx0 : d x = 0 := by omega
  have : IsEmpty (∀ y : ({x} : Finset V), Fin (d y)) :=
    ⟨fun a => Fin.elim0 (hx0 ▸ a ⟨x, Finset.mem_singleton_self x⟩)⟩
  have h0 : includeOp (Finset.empty_subset {x}) (1 : VolumeOp d ∅) =
      includeOp (Finset.empty_subset {x}) 0 :=
    ContinuousLinearMap.ext fun v => Subsingleton.elim _ _
  have h1 : (1 : VolumeOp d ∅) = 0 :=
    h.injective ∅ (by rw [← h.apply_includeOp (Finset.empty_subset {x}) (1 : VolumeOp d ∅), h0,
      h.apply_includeOp])
  have h2 := congrArg (fun O => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O
    (fun i => absurd i.2 (Finset.notMem_empty _)) fun i => absurd i.2 (Finset.notMem_empty _)) h1
  simp at h2

end algebra

/-- One site with a qubit. -/
abbrev One (_ : Unit) : ℕ := 2

/-- The diagonal family, into two copies of the algebra of all the sites, is compatible and
injective, but its union is not dense. -/
theorem not_isQuasiLocalAlgebra_diagonal :
    ¬ IsQuasiLocalAlgebra One (fun X => (intoAll (d := One) X).prod (intoAll (d := One) X)) := by
  intro h
  have hsub : (⋃ X, Set.range ((intoAll (d := One) X).prod (intoAll (d := One) X))) ⊆
      {z | z.1 = z.2} := by
    rintro z hz
    obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hz
    rfl
  have hc : IsClosed {z : VolumeOp One Finset.univ × VolumeOp One Finset.univ | z.1 = z.2} :=
    isClosed_eq continuous_fst continuous_snd
  have h1 : ((1 : VolumeOp One Finset.univ), (0 : VolumeOp One Finset.univ)) ∈
      {z : VolumeOp One Finset.univ × VolumeOp One Finset.univ | z.1 = z.2} :=
    closure_minimal hsub hc (h.dense _)
  have h2 := congrArg (fun O => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (fun _ => 0) fun _ => 0) h1
  simp at h2

/-- A compatible family into the zero algebra is not injective. -/
theorem not_isQuasiLocalAlgebra_of_subsingleton {A : Type*} [CStarAlgebra A] [Subsingleton A]
    (ι : ∀ X : Finset Unit, VolumeOp One X →⋆ₐ[ℂ] A) : ¬ IsQuasiLocalAlgebra One ι := fun h => by
  have h1 := h.injective Finset.univ (Subsingleton.elim (ι _ 1) (ι _ 0))
  have h2 := congrArg (fun O => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (fun _ => 0) fun _ => 0) h1
  simp at h2

/-- Two sites with qubits. -/
abbrev Two (_ : Bool) : ℕ := 2

/-- The sign of a configuration of two qubits at the site `false`, on the diagonal. -/
noncomputable def signFalse : unitary (VolumeOp Two Finset.univ) :=
  ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x =>
      if x ⟨false, Finset.mem_univ _⟩ = 0 then 1 else -1),
    Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Unitary.mem_iff.2 ⟨by
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        refine (Matrix.diagonal_eq_diagonal_iff.2 fun x => ?_).trans Matrix.diagonal_one
        simp only [Pi.star_apply]
        split_ifs <;> simp, by
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        refine (Matrix.diagonal_eq_diagonal_iff.2 fun x => ?_).trans Matrix.diagonal_one
        simp only [Pi.star_apply]
        split_ifs <;> simp⟩)⟩

/-- The embeddings of the proper subsets of two sites, each followed by the conjugation by a sign
on the site `false`: every range is the right one. -/
noncomputable def twisted (X : Finset Bool) : VolumeOp Two X →⋆ₐ[ℂ] VolumeOp Two Finset.univ :=
  if X = Finset.univ then intoAll X
  else (Unitary.conjStarAlgAut ℂ _ signFalse).toStarAlgHom.comp (intoAll X)

/-- Embeddings with the right ranges that do not commute with `a ↦ a ⊗ 1` give no quasi-local
algebra. -/
theorem not_isQuasiLocalAlgebra_twisted : ¬ IsQuasiLocalAlgebra Two twisted := by
  intro h
  have hne : ({false} : Finset Bool) ≠ Finset.univ := by decide
  have h1 := h.apply_includeOp (Finset.subset_univ {false})
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun _ _ => 1))
  simp only [twisted, if_pos, if_neg hne, intoAll_univ, StarAlgHom.comp_apply] at h1
  rw [show ∀ (e : VolumeOp Two Finset.univ ≃⋆ₐ[ℂ] VolumeOp Two Finset.univ) y,
    e.toStarAlgHom y = e y from fun _ _ => rfl, Unitary.conjStarAlgAut_apply] at h1
  rw [intoAll, includeHom_apply] at h1
  have h3 := congrArg (· * (signFalse : VolumeOp Two Finset.univ)) h1
  simp only [mul_assoc, Unitary.coe_star_mul_self, mul_one] at h3
  have h2 := congrArg (fun O => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O
    (fun i => cond i.1 0 1) fun _ => 0) h3
  simp only [signFalse, includeOp, localOpOn, map_mul, StarAlgEquiv.symm_apply_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton] at h2
  simp at h2
  norm_num at h2

/-! ### States -/

/-- The functional `(x, y) ↦ x + c (y - x)` on `ℂ × ℂ`. -/
def mix (c : ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ where
  toFun z := z.1 + c * (z.2 - z.1)
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r z := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- Every real weight in the unit interval gives a state. -/
theorem isState_mix {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsState (mix t) := by
  refine ⟨fun z => ?_, by simp [mix]⟩
  simp only [mix, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul, Prod.fst_star,
    Prod.snd_star, Complex.star_def, Complex.conj_mul']
  have e : (‖z.1‖ : ℂ) ^ 2 + t * ((‖z.2‖ : ℂ) ^ 2 - (‖z.1‖ : ℂ) ^ 2) =
      (((1 - t) * ‖z.1‖ ^ 2 + t * ‖z.2‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.zero_le_real]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 h1) (sq_nonneg _)) (mul_nonneg h0 (sq_nonneg _))

/-- The states of `ℂ × ℂ` are the mixtures of the two points. -/
theorem isState_iff (ω : ℂ × ℂ →ₗ[ℂ] ℂ) :
    IsState ω ↔ ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ ω = mix t := by
  refine ⟨fun h => ?_, ?_⟩
  · have hx := h.apply_star_mul_self_nonneg (1, 0)
    have hy := h.apply_star_mul_self_nonneg (0, 1)
    simp only [Prod.star_def, star_one, star_zero, Prod.mk_mul_mk, mul_one, mul_zero] at hx hy
    have hs : ω (1, 0) + ω (0, 1) = 1 := by
      rw [← map_add]
      refine (congrArg ω ?_).trans h.apply_one
      ext <;> simp
    rw [Complex.nonneg_iff] at hx hy
    refine ⟨(ω (0, 1)).re, ⟨hy.1, ?_⟩, ?_⟩
    · have := congrArg Complex.re hs
      simp only [Complex.add_re, Complex.one_re] at this
      linarith [hx.1]
    · have ht : ((ω (0, 1)).re : ℂ) = ω (0, 1) := Complex.ext (by simp) (by simpa using hy.2)
      refine LinearMap.ext fun z => ?_
      have hz : z = z.1 • ((1, 0) : ℂ × ℂ) + z.2 • ((0, 1) : ℂ × ℂ) := by simp
      rw [show ω z = z.1 * ω (1, 0) + z.2 * ω (0, 1) by
        conv_lhs => rw [hz]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]]
      show _ = z.1 + _ * (z.2 - z.1)
      rw [ht, eq_sub_of_add_eq hs]
      ring
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact isState_mix h0 h1

/-- The entry at the configuration `u` of the diagonal, a vector state. -/
noncomputable def entry {V : Type*} [DecidableEq V] {d : V → ℕ} {Λ : Finset V}
    (u : ∀ x : Λ, Fin (d x)) : VolumeOp d Λ →ₗ[ℂ] ℂ where
  toFun a := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm a u u
  map_add' a b := by simp
  map_smul' r a := by simp

set_option synthInstance.maxHeartbeats 100000 in
/-- The value of `a* b` at a configuration. -/
theorem entry_star_mul {V : Type*} [DecidableEq V] {d : V → ℕ} {Λ : Finset V}
    (u : ∀ x : Λ, Fin (d x)) (a b : VolumeOp d Λ) :
    entry u (star a * b) = ∑ x, star ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm a x u) *
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm b x u := by
  simp only [entry, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, map_star, Matrix.mul_apply]
  rfl

/-- Vector states on the noncommutative algebra of a volume. -/
theorem isState_entry {V : Type*} [DecidableEq V] {d : V → ℕ} {Λ : Finset V}
    (u : ∀ x : Λ, Fin (d x)) : IsState (entry u) := by
  refine ⟨fun a => ?_, by simp [entry]⟩
  rw [entry_star_mul]
  exact Finset.sum_nonneg fun x _ => star_mul_self_nonneg _

/-- A state is bounded by the norm. -/
theorem norm_apply_le {A : Type*} [CStarAlgebra A] {ω : A →ₗ[ℂ] ℂ} (h : IsState ω) (a : A) :
    ‖ω a‖ ≤ ‖a‖ :=
  h.norm_apply_le a

/-! ### Limit states -/

/-- The algebra of both sites is the quasi-local algebra of two qubits. -/
theorem isQuasiLocalAlgebra_two : IsQuasiLocalAlgebra Two (intoAll (d := Two)) :=
  isQuasiLocalAlgebra_intoAll fun _ => two_pos

/-- The operator of two qubits that is diagonal with the entries `E`. -/
noncomputable def diag (E : (∀ x : (Finset.univ : Finset Bool), Fin (Two x)) → ℂ) :
    VolumeOp Two Finset.univ :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal E)

/-- The diagonal operator multiplies each coordinate by its entry. -/
theorem diag_apply (E : (∀ x : (Finset.univ : Finset Bool), Fin (Two x)) → ℂ)
    (w : EuclideanSpace ℂ (∀ x : (Finset.univ : Finset Bool), Fin (Two x)))
    (x : ∀ x : (Finset.univ : Finset Bool), Fin (Two x)) : diag E w x = E x * w x := by
  show (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal E) w).ofLp x = _
  rw [Matrix.ofLp_toEuclideanCLM]
  exact Matrix.mulVec_diagonal E _ x

/-- The diagonal operator has these diagonal entries. -/
theorem entry_diag (E : (∀ x : (Finset.univ : Finset Bool), Fin (Two x)) → ℂ)
    (u : ∀ x : (Finset.univ : Finset Bool), Fin (Two x)) : entry u (diag E) = E u := by
  show (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal E)) u u = _
  rw [StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply_eq]

/-- The zero operator of a volume is self-adjoint. -/
theorem isSelfAdjoint_zero {V : Type*} [DecidableEq V] {d : V → ℕ} (X : Finset V) :
    IsSelfAdjoint (0 : VolumeOp d X) :=
  map_zero ContinuousLinearMap.adjoint

/-- An interaction with one term, on all the sites. -/
noncomputable def term (O : VolumeOp Two Finset.univ) (X : Finset Bool) : VolumeOp Two X :=
  if h : X = Finset.univ then h ▸ O else 0

/-- Its Hamiltonian on all the sites is the term. -/
theorem volumeHamiltonian_term (O : VolumeOp Two Finset.univ) :
    volumeHamiltonian (term O) Finset.univ = O := by
  rw [volumeHamiltonian, Finset.sum_eq_single_of_mem
    (⟨Finset.univ, Finset.mem_powerset.2 (Finset.subset_univ _)⟩) (Finset.mem_univ _)
    fun Y _ hY => ?_]
  · rw [includeOp_self]
    simp [term]
    rfl
  · rw [term, dif_neg fun h => hY (Subtype.ext h), ← includeHom_apply, map_zero]

/-- The energy of the two qubits: the number of sites in the state `1`. -/
noncomputable def count (x : ∀ i : (Finset.univ : Finset Bool), Fin (Two i)) : ℝ :=
  ((x ⟨false, Finset.mem_univ _⟩ : ℕ) : ℝ) + ((x ⟨true, Finset.mem_univ _⟩ : ℕ) : ℝ)

/-- The limit states of the number of excited sites on both qubits, for given sets of energies. -/
noncomputable abbrev countLimits (I : ℕ → Set ℝ) :
    Set (VolumeOp Two (Finset.univ : Finset Bool) →ₗ[ℂ] ℂ) :=
  limitStates isQuasiLocalAlgebra_two (term (diag fun x => (count x : ℂ))) (fun _ => Finset.univ) I

open Classical in
/-- The spectral projection of a real diagonal operator keeps the configurations with energy in
the set. -/
theorem spectralProjection_diag (E : (∀ x : (Finset.univ : Finset Bool), Fin (Two x)) → ℝ)
    (I : Set ℝ) :
    Quantum.SpectralFlow.spectralProjection (diag fun x => (E x : ℂ)) I =
      diag fun x => if E x ∈ I then 1 else 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Quantum.SpectralFlow.spectralProjection]
  have happly := diag_apply
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy => ?_
  · have hsum : diag (fun x => if E x ∈ I then 1 else 0) v =
        ∑ x, (if E x ∈ I then v x else 0) • EuclideanSpace.single x (1 : ℂ) := by
      ext u
      rw [happly, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single u]
      · rw [EuclideanSpace.single, WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single,
          Pi.single_eq_same]
        simp
      · intro x _ hx
        rw [EuclideanSpace.single, WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single,
          Pi.single_eq_of_ne (Ne.symm hx)]
        simp
      · exact fun h => absurd (Finset.mem_univ u) h
    rw [hsum]
    refine Submodule.sum_mem _ fun x _ => ?_
    split_ifs with hx
    · refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (E x)
        (Submodule.mem_iSup_of_mem hx (Module.End.mem_eigenspace_iff.2 ?_)))
      ext u
      rcases eq_or_ne u x with rfl | hu
      · rw [ContinuousLinearMap.coe_coe, happly, EuclideanSpace.single, WithLp.ofLp_smul,
          Pi.smul_apply, PiLp.ofLp_single, smul_eq_mul]
      · rw [ContinuousLinearMap.coe_coe, happly, EuclideanSpace.single, WithLp.ofLp_smul,
          Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_of_ne hu]
        simp
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · have hzero : ∀ u, E u ∉ I → y u = 0 := fun u hu => by
      have hle : (⨆ e ∈ I, Module.End.eigenspace (diag fun x => (E x : ℂ)).toLinearMap (e : ℂ)) ≤
          LinearMap.ker (EuclideanSpace.proj (𝕜 := ℂ) u).toLinearMap :=
        iSup₂_le fun e he w hw => by
          have h := congrArg (fun z : EuclideanSpace ℂ _ => z u) (Module.End.mem_eigenspace_iff.1 hw)
          simp only [ContinuousLinearMap.coe_coe, happly, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul] at h
          rcases mul_eq_mul_right_iff.1 h with h | h
          · exact absurd (Complex.ofReal_inj.1 h ▸ he) hu
          · exact LinearMap.mem_ker.2 h
      exact LinearMap.mem_ker.1 (hle hy)
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : E u ∈ I
    · rw [WithLp.ofLp_sub, Pi.sub_apply, happly]
      simp [hu]
    · simp [hzero u hu]

/-- The configuration of both qubits with every site in the state `i`. -/
def both (i : Fin 2) : ∀ x : (Finset.univ : Finset Bool), Fin (Two x) := fun _ => i

/-- The projection onto one configuration. -/
noncomputable def point (u : ∀ x : (Finset.univ : Finset Bool), Fin (Two x)) :
    VolumeOp Two Finset.univ :=
  diag (Pi.single u 1)

/-- The only configuration of energy at most `0` is `00`. -/
theorem spectralProjection_bottom :
    Quantum.SpectralFlow.spectralProjection (diag fun x => (count x : ℂ)) (Set.Iic 0) =
      point (both 0) := by
  rw [spectralProjection_diag, point]
  congr 1
  funext x
  rw [Pi.single_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · funext i
    have h0 : count x ≤ 0 := h
    simp only [count] at h0
    have h0' : (x ⟨false, Finset.mem_univ _⟩ : ℕ) + (x ⟨true, Finset.mem_univ _⟩ : ℕ) ≤ 0 := by
      exact_mod_cast h0
    have hf : (x ⟨false, Finset.mem_univ _⟩ : ℕ) = 0 := by omega
    have ht : (x ⟨true, Finset.mem_univ _⟩ : ℕ) = 0 := by omega
    rcases i with ⟨(_ | _), _⟩
    · exact Fin.ext hf
    · exact Fin.ext ht
  · subst h
    simp [count, both]

/-- The only configuration of energy at least `2` is `11`. -/
theorem spectralProjection_top :
    Quantum.SpectralFlow.spectralProjection (diag fun x => (count x : ℂ)) (Set.Ici 2) =
      point (both 1) := by
  rw [spectralProjection_diag, point]
  congr 1
  funext x
  rw [Pi.single_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · funext i
    have h0 : (2 : ℝ) ≤ count x := h
    simp only [count] at h0
    have h0' : 2 ≤ (x ⟨false, Finset.mem_univ _⟩ : ℕ) + (x ⟨true, Finset.mem_univ _⟩ : ℕ) := by
      exact_mod_cast h0
    have hf := (x ⟨false, Finset.mem_univ _⟩).isLt
    have ht := (x ⟨true, Finset.mem_univ _⟩).isLt
    simp only [Two] at hf ht
    rcases i with ⟨(_ | _), _⟩ <;> refine Fin.ext ?_ <;>
      simp only [both, Fin.val_one] <;> omega
  · subst h
    norm_num [count, both]

/-- A state of value one on the projection onto a configuration is that configuration. -/
theorem eq_entry_of_point {η : VolumeOp Two (Finset.univ : Finset Bool) →ₗ[ℂ] ℂ} (hη : IsState η)
    {u : ∀ x : (Finset.univ : Finset Bool), Fin (Two x)} (h : η (point u) = 1) : η = entry u := by
  have hp : IsStarProjection (point u) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, point, diag, ← map_mul, Matrix.diagonal_mul_diagonal]
      congr 2
      funext x
      by_cases hx : x = u
      · rw [hx, Pi.single_eq_same]; simp
      · rw [Pi.single_eq_of_ne hx]; simp
    · rw [IsSelfAdjoint, point, diag, ← map_star, Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose]
      congr 2
      funext x
      by_cases hx : x = u
      · rw [hx, Pi.star_apply, Pi.single_eq_same]; simp
      · rw [Pi.star_apply, Pi.single_eq_of_ne hx]; simp
  refine LinearMap.ext fun a => ?_
  have hcorner : point u * a * point u = entry u a • point u := by
    refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun x y => ?_)
    simp only [point, diag, map_mul, map_smul, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.smul_apply, entry, LinearMap.coe_mk, AddHom.coe_mk]
    rcases eq_or_ne x y with rfl | hxy
    · rw [Matrix.diagonal_apply_eq]
      rcases eq_or_ne x u with rfl | hx
      · rw [Pi.single_eq_same]; simp
      · rw [Pi.single_eq_of_ne hx]; simp
    · rw [Matrix.diagonal_apply_ne _ hxy]
      rcases eq_or_ne x u with rfl | hx
      · rw [Pi.single_eq_of_ne (Ne.symm hxy)]; simp
      · rw [Pi.single_eq_of_ne hx]; simp
  rw [hη.apply_corner hp h, hcorner, map_smul, h, smul_eq_mul, mul_one]

/-- A configuration has value one on its own projection. -/
theorem entry_point (u : ∀ x : (Finset.univ : Finset Bool), Fin (Two x)) :
    entry u (point u) = 1 := by
  rw [point, entry_diag, Pi.single_eq_same]

/-- The two configurations differ on each other's projections. -/
theorem entry_point_both_ne {i j : Fin 2} (h : i ≠ j) : entry (both i) (point (both j)) = 0 := by
  rw [point, entry_diag, Pi.single_eq_of_ne]
  exact fun he => h (congrFun he ⟨false, Finset.mem_univ _⟩)

/-- The value of a supported state of both qubits is read on the spectral projection itself. -/
theorem apply_projection (η : VolumeOp Two (Finset.univ : Finset Bool) →ₗ[ℂ] ℂ) (I : Set ℝ) :
    η (intoAll (d := Two) Finset.univ (Quantum.SpectralFlow.spectralProjection
      (volumeHamiltonian (term (diag fun x => (count x : ℂ))) Finset.univ) I)) =
      η (Quantum.SpectralFlow.spectralProjection (diag fun x => (count x : ℂ)) I) := by
  rw [intoAll_univ, volumeHamiltonian_term]

/-- Along the constant interval at the bottom only `00` is a limit. -/
theorem limitStates_const :
    countLimits (fun _ => Set.Iic 0) = {entry (both 0)} := by
  refine Set.ext fun ω => ⟨?_, ?_⟩
  · rintro ⟨n, η, -, hη, hlim⟩
    have hk : ∀ k, η k = entry (both 0) := fun k => eq_entry_of_point (hη k).1 (by
      rw [← spectralProjection_bottom, ← apply_projection]; exact (hη k).2)
    refine LinearMap.ext fun a => tendsto_nhds_unique (hlim a) ?_
    simp only [hk]
    exact tendsto_const_nhds
  · rintro rfl
    exact ⟨id, fun _ => entry (both 0), tendsto_id, fun _ => ⟨isState_entry _, by
      rw [apply_projection, spectralProjection_bottom, entry_point]⟩, fun _ => tendsto_const_nhds⟩

/-- Along alternating intervals both ends are limits and their mixture is not. -/
theorem limitStates_alternating :
    entry (both 0) ∈ countLimits (fun n => if n % 2 = 0 then Set.Iic 0 else Set.Ici 2) ∧
      entry (both 1) ∈ countLimits (fun n => if n % 2 = 0 then Set.Iic 0 else Set.Ici 2) ∧
      (1 / 2 : ℂ) • entry (both 0) + (1 / 2 : ℂ) • entry (both 1) ∉
        countLimits (fun n => if n % 2 = 0 then Set.Iic 0 else Set.Ici 2) := by
  refine ⟨⟨fun k => 2 * k, fun _ => entry (both 0),
      tendsto_atTop_mono (fun k => show k ≤ _ by omega) tendsto_id,
      fun k => ⟨isState_entry _, by
        beta_reduce
        rw [apply_projection, if_pos (by omega), spectralProjection_bottom, entry_point]⟩,
      fun _ => tendsto_const_nhds⟩,
    ⟨fun k => 2 * k + 1, fun _ => entry (both 1),
      tendsto_atTop_mono (fun k => show k ≤ _ by omega) tendsto_id,
      fun k => ⟨isState_entry _, by
        beta_reduce
        rw [apply_projection, if_neg (by omega), spectralProjection_top, entry_point]⟩,
      fun _ => tendsto_const_nhds⟩, ?_⟩
  rintro ⟨n, η, -, hη, hlim⟩
  have hk : ∀ k, η k (point (both 0)) = 1 ∨ η k (point (both 0)) = 0 := fun k => by
    have h := (hη k).2
    beta_reduce at h
    rw [apply_projection] at h
    split_ifs at h
    · rw [spectralProjection_bottom] at h
      exact Or.inl h
    · rw [spectralProjection_top] at h
      rw [eq_entry_of_point (hη k).1 h]
      exact Or.inr (entry_point_both_ne (by decide))
  have hc : IsClosed ({1, 0} : Set ℂ) := (Set.toFinite _).isClosed
  have hm := hc.mem_of_tendsto (hlim (point (both 0)))
    (Eventually.of_forall fun k => by simpa using hk k)
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, entry_point,
    entry_point_both_ne (by decide)] at hm
  norm_num at hm

/-- Finitely many indices do not matter. -/
theorem notMem_limitStates_eventually :
    entry (both 0) ∉ countLimits (fun n => if n = 0 then Set.Iic 0 else Set.Ici 2) := by
  rintro ⟨n, η, hn, hη, hlim⟩
  have h : ∀ᶠ k in atTop, η k (point (both 0)) = 0 := by
    filter_upwards [hn.eventually_ge_atTop 1] with k hk
    have h := (hη k).2
    beta_reduce at h
    rw [apply_projection, if_neg (show n k ≠ 0 by omega), spectralProjection_top] at h
    rw [eq_entry_of_point (hη k).1 h]
    exact entry_point_both_ne (by decide)
  have h' := tendsto_nhds_unique (hlim (point (both 0)))
    (tendsto_const_nhds.congr' (EventuallyEq.symm h))
  rw [entry_point] at h'
  exact one_ne_zero h'

/-- With all energies every state is a limit, the mixed ones too. -/
theorem limitStates_univ : countLimits (fun _ => Set.univ) = {ω | IsState ω} := by
  refine Set.ext fun ω => ⟨fun h => isState_of_mem_limitStates h,
    fun h => ⟨id, fun _ => ω, tendsto_id, fun _ => ⟨h, ?_⟩, fun _ => tendsto_const_nhds⟩⟩
  rw [apply_projection, spectralProjection_diag]
  simp only [Set.mem_univ, if_true, diag, Matrix.diagonal_one, map_one]
  exact h.apply_one

/-- No state has an energy in the empty set. -/
theorem limitStates_empty : countLimits (fun _ => ∅) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro ω ⟨n, η, -, hη, -⟩
  have h := (hη 0).2
  beta_reduce at h
  rw [apply_projection, spectralProjection_diag] at h
  simp only [Set.mem_empty_iff_false, if_false, diag, Matrix.diagonal_zero, map_zero] at h
  exact zero_ne_one h

section Mixtures

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

open Quantum.SpectralFlow in
/-- **The source's states.** The restrictions to a volume of the states of value one on a spectral
projection are exactly the mixtures of vectors of that energy range. -/
theorem exists_state_iff_mixture (hι : IsQuasiLocalAlgebra d ι) {Λ : Finset V}
    (H : VolumeOp d Λ) (I : Set ℝ) (ω : VolumeOp d Λ →ₗ[ℂ] ℂ) :
    (∃ η : A →ₗ[ℂ] ℂ, IsState η ∧ η (ι Λ (spectralProjection H I)) = 1 ∧
        ∀ a, η (ι Λ a) = ω a) ↔
      ∃ v : (∀ x : Λ, Fin (d x)) → EuclideanSpace ℂ (∀ x : Λ, Fin (d x)),
        (∀ i, v i ∈ ⨆ e ∈ I, Module.End.eigenspace H.toLinearMap (e : ℂ)) ∧
          ∑ i, ‖v i‖ ^ 2 = 1 ∧ ∀ a, ω a = ∑ i, inner ℂ (v i) (a (v i)) := by
  constructor
  · rintro ⟨η, hη, h1, heq⟩
    exact (isState_apply_starProjection_eq_one_iff _ ω).1 ⟨⟨fun a => by
      rw [← heq, map_mul, map_star]; exact hη.apply_star_mul_self_nonneg _,
      by rw [← heq, map_one, hη.apply_one]⟩, by rw [← heq]; exact h1⟩
  rintro ⟨v, hv, hn, hω⟩
  set K := ⨆ e ∈ I, Module.End.eigenspace H.toLinearMap (e : ℂ) with hK
  have hone : ∀ i, v i ≠ 0 → ∃ η : A →ₗ[ℂ] ℂ, IsState η ∧
      ∀ a : VolumeOp d Λ, ((‖v i‖ : ℂ) ^ 2) * η (ι Λ a) = inner ℂ (v i) (a (v i)) := by
    intro i hi
    set q := (ℂ ∙ v i).starProjection with hq
    have hq0 : ι Λ q ≠ 0 := fun h => hi (by
      have h' : q = 0 := hι.injective Λ (h.trans (map_zero _).symm)
      rw [← (Submodule.starProjection_eq_self_iff (K := ℂ ∙ v i)).2
        (Submodule.mem_span_singleton_self (v i))]
      exact congrArg (fun P : VolumeOp d Λ => P (v i)) h')
    obtain ⟨η, hη, h1⟩ := exists_isState_apply_eq_one (isStarProjection_starProjection.map _) hq0
    refine ⟨η, hη, fun a => ?_⟩
    have hn0 : (‖v i‖ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hi))
    have hcorner : q * a * q = (inner ℂ (v i) (a (v i)) / (‖v i‖ : ℂ) ^ 2) • q := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [hq, mul_apply_eq_comp, Submodule.starProjection_singleton, map_smul,
        smul_apply, smul_smul]
      congr 1
      push_cast
      field_simp
      ring_nf
      rfl
    rw [hη.apply_corner (isStarProjection_starProjection.map _) h1, ← map_mul, ← map_mul, hcorner,
      map_smul, map_smul, h1, smul_eq_mul, mul_one, mul_div_cancel₀ _ hn0]
  choose η hη hval using hone
  classical
  let f : (∀ x : Λ, Fin (d x)) → A →ₗ[ℂ] ℂ := fun i =>
    if hi : v i = 0 then 0 else ((‖v i‖ : ℂ) ^ 2) • η i hi
  have hf : ∀ i a, f i (ι Λ a) = inner ℂ (v i) (a (v i)) := fun i a => by
    by_cases hi : v i = 0
    · simp [f, hi]
    · simp only [f, dif_neg hi, LinearMap.smul_apply, smul_eq_mul, hval i hi a]
  have hsum : ∀ a, (∑ i, f i) (ι Λ a) = ω a := fun a => by
    rw [LinearMap.sum_apply, hω]
    exact Finset.sum_congr rfl fun i _ => hf i a
  have hω' := (isState_apply_starProjection_eq_one_iff K ω).2 ⟨v, hv, hn, hω⟩
  refine ⟨∑ i, f i, ⟨fun a => ?_, by rw [← map_one (ι Λ), hsum]; exact hω'.1.apply_one⟩,
    by rw [hsum]; exact hω'.2, hsum⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : v i = 0
  · simp [f, hi]
  · simp only [f, dif_neg hi, LinearMap.smul_apply, smul_eq_mul]
    refine mul_nonneg ?_ ((hη i hi).apply_star_mul_self_nonneg a)
    exact_mod_cast sq_nonneg ‖v i‖

/-- **Sequences suffice.** Over countably many sites every weak-* cluster point of the states of
the spectral subspaces is the limit of a sequence of them. -/
theorem mem_limitStates_of_cluster [Countable V] (hι : IsQuasiLocalAlgebra d ι)
    (Φ : ∀ X : Finset V, VolumeOp d X) (Λ : ℕ → Finset V) (I : ℕ → Set ℝ) {ω : A →ₗ[ℂ] ℂ}
    (hω : IsState ω)
    (h : ∀ (F : Finset A) (N : ℕ) (ε : ℝ), 0 < ε → ∃ n ≥ N, ∃ η : A →ₗ[ℂ] ℂ, IsState η ∧
      η (ι (Λ n) (Quantum.SpectralFlow.spectralProjection (volumeHamiltonian Φ (Λ n)) (I n))) = 1 ∧
      ∀ a ∈ F, ‖η a - ω a‖ < ε) :
    ω ∈ limitStates hι Φ Λ I := by
  classical
  have := hι.separableSpace
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq A
  choose n hn η hη h1 hF using fun k : ℕ =>
    h ((Finset.range (k + 1)).image u) k (1 / (k + 1)) Nat.one_div_pos_of_nat
  refine ⟨n, η, tendsto_atTop_mono hn tendsto_id, fun k => ⟨hη k, h1 k⟩, fun a => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := hu.exists_dist_lt a (show (0 : ℝ) < ε / 3 by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
  refine ⟨max j m, fun k hk => ?_⟩
  have h3 : ‖η k (u j) - ω (u j)‖ < ε / 3 := by
    refine (hF k _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)).trans_le
      (le_trans ?_ hm.le)
    have : (m : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
    gcongr
  have h2 : ‖a - u j‖ < ε / 3 := by rwa [← dist_eq_norm]
  have e1 := (hη k).norm_apply_le (a - u j)
  have e2 := hω.norm_apply_le (a - u j)
  rw [map_sub] at e1 e2
  rw [dist_eq_norm]
  calc ‖η k a - ω a‖ = ‖(η k a - η k (u j)) + (η k (u j) - ω (u j)) - (ω a - ω (u j))‖ := by
        congr 1; abel
    _ ≤ ‖η k a - η k (u j)‖ + ‖η k (u j) - ω (u j)‖ + ‖ω a - ω (u j)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

end Mixtures

/-! ### Ground states -/

/-- The ground inequality at the configuration `u` for a diagonal energy. -/
theorem entry_commutator_diag (E : (∀ x : (Finset.univ : Finset Bool), Fin (Two x)) → ℂ)
    (u : ∀ x : (Finset.univ : Finset Bool), Fin (Two x)) (a : VolumeOp Two Finset.univ) :
    entry u (star a * (diag E * a - a * diag E)) =
      ∑ x, star ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm a x u) *
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm a x u * (E x - E u) := by
  rw [entry_star_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [diag, map_sub, map_mul, StarAlgEquiv.symm_apply_apply, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- A real diagonal operator is self-adjoint. -/
theorem isSelfAdjoint_diag {Λ : Finset Bool} (E : (∀ x : Λ, Fin (Two x)) → ℝ) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x => (E x : ℂ)) :
      VolumeOp Two Λ) := by
  rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 2
  funext x
  simp

/-- A single real diagonal term is a self-adjoint interaction. -/
theorem isSelfAdjoint_term (E : (∀ x : (Finset.univ : Finset Bool), Fin (Two x)) → ℝ)
    (X : Finset Bool) : IsSelfAdjoint (term (diag fun x => (E x : ℂ)) X) := by
  rw [term]
  split_ifs with h
  · subst h
    exact isSelfAdjoint_diag E
  · exact isSelfAdjoint_zero _

/-- A configuration of least energy on two qubits is a ground state; volumes that are too small
are not asked. -/
theorem isGroundState_of_least (E : (∀ x : (Finset.univ : Finset Bool), Fin (Two x)) → ℝ)
    (Φ : ∀ X : Finset Bool, VolumeOp Two X)
    (hΦ : volumeHamiltonian Φ Finset.univ = diag fun x => (E x : ℂ))
    (hΦsa : ∀ X, IsSelfAdjoint (Φ X))
    (u : ∀ x : (Finset.univ : Finset Bool), Fin (Two x)) (hu : ∀ x, E u ≤ E x) :
    IsGroundState (intoAll (d := Two)) Φ (entry u) := by
  refine ⟨isQuasiLocalAlgebra_two, isState_entry u, hΦsa, fun X a => ⟨_, tendsto_const_nhds.congr'
    ((eventually_ge_atTop Finset.univ).mono fun Λ hΛ => by
      rw [(le_antisymm (Finset.subset_univ Λ) hΛ : Λ = Finset.univ)]), ?_⟩⟩
  beta_reduce
  rw [show intoAll (d := Two) Finset.univ (volumeHamiltonian Φ Finset.univ) =
    diag (fun x => (E x : ℂ)) by rw [intoAll_univ, hΦ], entry_commutator_diag]
  refine Finset.sum_nonneg fun x _ => mul_nonneg (star_mul_self_nonneg _) ?_
  rw [← Complex.ofReal_sub, Complex.zero_le_real]
  exact sub_nonneg.2 (hu x)

/-- The configuration `00` is a ground state of the number of excited sites. -/
theorem isGroundState_count :
    IsGroundState (intoAll (d := Two)) (term (diag fun x => (count x : ℂ)))
      (entry fun _ => 0) :=
  isGroundState_of_least count _ (volumeHamiltonian_term _) (isSelfAdjoint_term count) _ fun x => by
    simp only [count, Fin.val_zero, Nat.cast_zero, add_zero]
    positivity

/-- Subtracting a number from the energy leaves the ground state, whatever sign it then has. -/
theorem isGroundState_count_shift (c : ℝ) :
    IsGroundState (intoAll (d := Two)) (term (diag fun x => ((count x - c : ℝ) : ℂ)))
      (entry fun _ => 0) :=
  isGroundState_of_least _ _ (volumeHamiltonian_term _) (isSelfAdjoint_term _) _ fun x => by
    simp only [count, Fin.val_zero, Nat.cast_zero, add_zero, zero_sub]
    have : (0 : ℝ) ≤ ((x ⟨false, Finset.mem_univ _⟩ : ℕ) : ℝ) +
        ((x ⟨true, Finset.mem_univ _⟩ : ℕ) : ℝ) := by positivity
    linarith

/-- The configuration `11` is no ground state of the number of excited sites. -/
theorem not_isGroundState_count :
    ¬ IsGroundState (intoAll (d := Two)) (term (diag fun x => (count x : ℂ)))
      (entry fun _ => 1) := by
  intro h
  obtain ⟨b, hb, hΛ⟩ := h.nonneg Finset.univ (Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.single (fun _ => 0) (fun _ => 1) 1))
  have hc := tendsto_nhds_unique hb (tendsto_const_nhds.congr'
    ((eventually_ge_atTop Finset.univ).mono fun Λ hΛ' => by
      rw [(le_antisymm (Finset.subset_univ Λ) hΛ' : Λ = Finset.univ)]))
  rw [hc] at hΛ
  beta_reduce at hΛ
  rw [volumeHamiltonian_term] at hΛ
  simp only [intoAll_univ] at hΛ
  rw [entry_commutator_diag] at hΛ
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))] at hΛ
  · rw [StarAlgEquiv.symm_apply_apply, Matrix.single_apply, if_pos ⟨rfl, rfl⟩] at hΛ
    simp only [count] at hΛ
    norm_num [Complex.nonneg_iff] at hΛ
  · intro x _ hx
    rw [StarAlgEquiv.symm_apply_apply, Matrix.single_apply, if_neg fun h => hx h.1.symm]
    simp
  · exact fun h0 => absurd (Finset.mem_univ _) h0

/-- The interaction with minus the excitation of the site `false` on that site, made up for on
both sites. -/
noncomputable def split (X : Finset Bool) : VolumeOp Two X :=
  (if h : X = {false} then
      -Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal fun x => ((x ⟨false, by simp [h]⟩ : ℕ) : ℂ))
    else 0) +
  term (diag fun x => (count x : ℂ) + ((x ⟨false, Finset.mem_univ _⟩ : ℕ) : ℂ)) X

/-- Its energy on both sites is the number of excited sites. -/
theorem volumeHamiltonian_split :
    volumeHamiltonian split Finset.univ = diag fun x => (count x : ℂ) := by
  have hne : ({false} : Finset Bool) ≠ Finset.univ := by decide
  rw [volumeHamiltonian]
  simp only [split, ← includeHom_apply, map_add, Finset.sum_add_distrib]
  simp only [includeHom_apply]
  rw [show (∑ X : (Finset.univ : Finset Bool).powerset,
      includeOp (Finset.mem_powerset.1 X.2)
        (term (diag fun x => (count x : ℂ) + ((x ⟨false, Finset.mem_univ _⟩ : ℕ) : ℂ)) X)) =
      diag fun x => (count x : ℂ) + ((x ⟨false, Finset.mem_univ _⟩ : ℕ) : ℂ) from
    volumeHamiltonian_term _]
  rw [Finset.sum_eq_single_of_mem ⟨{false}, Finset.mem_powerset.2 (Finset.subset_univ _)⟩
    (Finset.mem_univ _) fun Y _ hY => by
      rw [dif_neg fun h => hY (Subtype.ext h), ← includeHom_apply, map_zero]]
  rw [dif_pos rfl]
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun x y => ?_)
  simp only [diag, includeOp, localOpOn, map_add, map_neg, StarAlgEquiv.symm_apply_apply,
    Matrix.add_apply, Matrix.of_apply, Matrix.neg_apply, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  rcases eq_or_ne x y with rfl | hxy
  · rw [Matrix.diagonal_apply_eq (fun x : ∀ i : (Finset.univ : Finset Bool), Fin (Two i) =>
      (count x : ℂ)),
      Matrix.diagonal_apply_eq (fun x : ∀ i : (Finset.univ : Finset Bool), Fin (Two i) =>
        (count x : ℂ) + ((x ⟨false, Finset.mem_univ _⟩ : ℕ) : ℂ))]
    simp
  · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hxy, add_zero]
    split_ifs with h
    · refine neg_eq_zero.2 (Matrix.diagonal_apply_ne _ fun he => hxy (funext fun i => ?_))
      by_cases hi : (i : Bool) = false
      · exact congrFun he ⟨i, by simpa using hi⟩
      · exact h i hi
    · rfl

/-- Its terms are self-adjoint. -/
theorem isSelfAdjoint_split (X : Finset Bool) : IsSelfAdjoint (split X) := by
  rw [split, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs with h
    · have := isSelfAdjoint_diag (Λ := X) fun x => ((x ⟨false, by simp [h]⟩ : ℕ) : ℝ)
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at this
      simp only [Complex.ofReal_natCast] at this
      rw [map_neg, this]
    · exact map_zero _
  · have := isSelfAdjoint_term (fun x => count x + ((x ⟨false, Finset.mem_univ _⟩ : ℕ) : ℝ)) X
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at this
    simp only [Complex.ofReal_add, Complex.ofReal_natCast] at this
    exact this

/-- Small volumes do not count: `00` is a ground state also when the term of the site `false`
alone lowers the energy of the other configuration. -/
theorem isGroundState_split :
    IsGroundState (intoAll (d := Two)) split (entry fun _ => 0) :=
  isGroundState_of_least count _ volumeHamiltonian_split isSelfAdjoint_split _ fun x => by
    simp only [count, Fin.val_zero, Nat.cast_zero, add_zero]
    positivity

/-- Without interaction every state is a ground state, and only states are. -/
theorem isGroundState_zero_iff {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*}
    [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra d ι) (ω : A →ₗ[ℂ] ℂ) :
    IsGroundState ι (fun _ => 0) ω ↔ IsState ω := by
  refine ⟨fun h => h.isState, fun h => ⟨hι, h, fun _ => isSelfAdjoint_zero _, fun X a => ⟨0, ?_, by simp⟩⟩⟩
  have hH : ∀ Λ, volumeHamiltonian (d := d) (fun _ => 0) Λ = 0 := fun Λ =>
    Finset.sum_eq_zero fun Y _ => by rw [← includeHom_apply, map_zero]
  simp [hH]

/-- Maps that give no quasi-local algebra have no ground states: two copies of the algebra of a
qubit are not generated by it. -/
theorem not_isGroundState_diagonal
    (ω : VolumeOp One Finset.univ × VolumeOp One Finset.univ →ₗ[ℂ] ℂ) :
    ¬ IsGroundState (fun X => (intoAll (d := One) X).prod (intoAll (d := One) X)) (fun _ => 0) ω :=
  fun h => not_isQuasiLocalAlgebra_diagonal h.isQuasiLocalAlgebra

/-- An interaction with a term that is not self-adjoint has no ground states. -/
theorem not_isGroundState_imaginary (ω : VolumeOp Two (Finset.univ : Finset Bool) →ₗ[ℂ] ℂ) :
    ¬ IsGroundState (intoAll (d := Two)) (fun X => Complex.I • (1 : VolumeOp Two X)) ω := fun h => by
  have h1 := h.isSelfAdjoint ∅
  have h2 := congrArg (fun O => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O
    (fun i => absurd i.2 (Finset.notMem_empty _)) fun i => absurd i.2 (Finset.notMem_empty _))
    h1.star_eq
  simp [star_smul, Complex.ext_iff] at h2
  norm_num at h2

/-- For an interaction of finite range on `ℤ ^ ν` the commutators with every local element
converge, so the condition is not empty. -/
theorem exists_tendsto_commutator {ν : ℕ} {d : (Fin ν → ℤ) → ℕ} {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) {R : ℝ}
    {Φ : ∀ X : Finset (Fin ν → ℤ), VolumeOp d X}
    (hΦ : ∀ X : Finset (Fin ν → ℤ), (∃ x ∈ X, ∃ y ∈ X, R < dist x y) → Φ X = 0)
    (X : Finset (Fin ν → ℤ)) (a : VolumeOp d X) :
    ∃ b, Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ))
      atTop (𝓝 b) := by
  obtain ⟨N, hN⟩ := exists_finset_of_range dist R (fun x => finite_dist_le x R) hΦ X
  obtain ⟨c, hc⟩ := hι.exists_commutator_volumeHamiltonian_eq Φ X N hN a
  exact ⟨c, tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun Λ hΛ => (hc Λ hΛ).symm)⟩

/-- Limits of states of energy tending to the least one are ground states. -/
theorem isGroundState_of_mem_limitStates {ν : ℕ} {d : (Fin ν → ℤ) → ℕ} {A : Type*}
    [CStarAlgebra A] {ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra d ι) {R C : ℝ} {Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp d X}
    (hΦ : IsAdmissibleFamily dist R C Φ) {Λ : ℕ → Finset (Fin ν → ℤ)} (hΛ : Monotone Λ)
    (hΛ' : ∀ x, ∃ n, x ∈ Λ n) {ω : A →ₗ[ℂ] ℂ}
    (hω : ω ∈ limitStates hι (Φ 0) Λ
      fun n => Set.Iic (sInf (spectrum ℝ (volumeHamiltonian (Φ 0) (Λ n))))) :
    IsGroundState ι (Φ 0) ω :=
  hΦ.isGroundState_of_mem_limitStates hι (Set.left_mem_Icc.2 zero_le_one) hΛ hΛ'
    (ε := fun _ => 0) (fun _ => le_rfl) (fun _ => by simp) tendsto_const_nhds hω

/-- **Ground states exist.** A self-adjoint interaction of finite range of qubits on `ℤ ^ ν` has a
ground state. -/
theorem exists_isGroundState_lattice {ν : ℕ} {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {R : ℝ}
    {Φ : ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => 2) X} (hsa : ∀ X, IsSelfAdjoint (Φ X))
    (hΦ : ∀ X : Finset (Fin ν → ℤ), (∃ x ∈ X, ∃ y ∈ X, R < dist x y) → Φ X = 0) :
    ∃ ω, IsGroundState ι Φ ω := by
  let Λ : ℕ → Finset (Fin ν → ℤ) := fun n => Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n
  have hΛ : Monotone Λ := fun m n h x hx => by
    simp only [Λ, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
    exact fun i => by have := hx i; omega
  have hΛ' : ∀ x, ∃ n, x ∈ Λ n := fun x => by
    refine ⟨Finset.univ.sup fun i => (x i).natAbs, ?_⟩
    simp only [Λ, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have := Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
    omega
  obtain ⟨ω, hω⟩ := limitStates_spectralProjection_nonempty hι (fun _ => two_pos) Λ Φ
    (fun k => Lattice.isSelfAdjoint_volumeHamiltonian (Λ k) hsa)
    (μ := fun k => sInf (spectrum ℝ (volumeHamiltonian Φ (Λ k)))) fun _ => le_rfl
  exact ⟨ω, Quantum.Lattice.isGroundState_of_mem_limitStates hι
    (exists_finset_of_range dist R (fun x => finite_dist_le x R) hΦ) hΛ hΛ' hsa
    (μ := fun k => sInf (spectrum ℝ (volumeHamiltonian Φ (Λ k)))) (ε := fun _ => 0)
    (fun _ => le_rfl) (fun _ => by simp) tendsto_const_nhds hω⟩

/-! ### Limit states of spectral projections -/

open Quantum.SpectralFlow in
/-- Limit states of low-energy projections exist on the chain of qubits. -/
theorem limitStates_chain_nonempty {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ : ℤ => 2) ι) (Λ : ℕ → Finset ℤ)
    (Φ : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X)
    (hH : ∀ k, IsSelfAdjoint (volumeHamiltonian Φ (Λ k))) {μ : ℕ → ℝ}
    (hμ : ∀ k, sInf (spectrum ℝ (volumeHamiltonian Φ (Λ k))) ≤ μ k) :
    (limitStates hι Φ Λ fun k => Set.Iic (μ k)).Nonempty :=
  limitStates_spectralProjection_nonempty hι (fun _ => two_pos) Λ Φ hH hμ

open Quantum.SpectralFlow in
/-- The states of value one on a spectral projection are the mixtures of vectors of energy below
the level. -/
theorem isState_apply_spectralProjection_chain (Λ : Finset ℤ) (H : VolumeOp (fun _ => 2) Λ)
    (μ : ℝ) (ω : VolumeOp (fun _ => 2) Λ →ₗ[ℂ] ℂ) :
    IsState ω ∧ ω (spectralProjection H (Set.Iic μ)) = 1 ↔
      ∃ v : (∀ _ : Λ, Fin 2) → EuclideanSpace ℂ (∀ _ : Λ, Fin 2),
        (∀ i, v i ∈ ⨆ e ∈ Set.Iic μ, Module.End.eigenspace H.toLinearMap (e : ℂ)) ∧
          ∑ i, ‖v i‖ ^ 2 = 1 ∧ ∀ a, ω a = ∑ i, inner ℂ (v i) (a (v i)) :=
  isState_apply_spectralProjection_eq_one_iff H μ ω

open Quantum.SpectralFlow in
/-- At level `0` the configuration `00` has value one on the spectral projection of the number of
excited sites, and `11`, of energy above the level, does not. -/
theorem entry_spectralProjection_count :
    entry (fun _ => 0) (spectralProjection (diag fun x => (count x : ℂ)) (Set.Iic 0)) = 1 ∧
      entry (fun _ => 1) (spectralProjection (diag fun x => (count x : ℂ)) (Set.Iic 0)) ≠ 1 := by
  set K := ⨆ e ∈ Set.Iic (0 : ℝ), Module.End.eigenspace (diag fun x => (count x : ℂ)).toLinearMap (e : ℂ)
    with hK
  have hP : spectralProjection (diag fun x => (count x : ℂ)) (Set.Iic 0) = K.starProjection := rfl
  have happly : ∀ (u : ∀ i : (Finset.univ : Finset Bool), Fin (Two i)),
      entry u K.starProjection = K.starProjection (EuclideanSpace.single u 1) u := by
    intro u
    conv_rhs => rw [← StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ)) K.starProjection]
    rw [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single_one]
    rfl
  constructor
  · rw [hP, happly, Submodule.starProjection_eq_self_iff.2]
    · exact (congrFun (PiLp.ofLp_single ..) _).trans (Pi.single_eq_same ..)
    · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (Set.mem_Iic.2 le_rfl) ?_)
      rw [Module.End.mem_eigenspace_iff]
      ext x
      simp only [diag, ContinuousLinearMap.coe_coe, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul,
        Matrix.mulVec_diagonal, EuclideanSpace.single, PiLp.ofLp_single, Pi.smul_apply, Pi.single_apply]
      split_ifs with hx
      · subst hx; simp [count]
      · simp
  · have hker : ∀ v ∈ K, v (fun _ => 1) = 0 := by
      have : K ≤ LinearMap.ker (PiLp.projₗ 2 (fun _ : (∀ i : (Finset.univ : Finset Bool), Fin (Two i)) => ℂ) (𝕜 := ℂ) (fun _ => 1)) := by
        refine iSup₂_le fun e he v hv => ?_
        rw [Module.End.mem_eigenspace_iff] at hv
        have h := congrArg (fun w : EuclideanSpace ℂ (∀ i : (Finset.univ : Finset Bool), Fin (Two i)) => w (fun _ => 1)) hv
        simp only [diag, ContinuousLinearMap.coe_coe, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul,
          Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
        rcases mul_eq_mul_right_iff.1 h with h | h
        · have : e ≤ 0 := he
          rw [Complex.ofReal_inj] at h
          norm_num [count] at h
          linarith
        · exact LinearMap.mem_ker.2 h
      exact fun v hv => LinearMap.mem_ker.1 (this hv)
    rw [hP, happly, hker _ (Submodule.starProjection_apply_mem K _)]
    exact zero_ne_one

end Quantum.Lattice.QuasiLocalSanity
