import Canon.RingTheory.HopfAlgebra.ProalgebraicCompletion
import Canon.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.Tactic.LinearCombination

universe u v

open Polynomial

namespace Representation

variable {k : Type u} [Field k]

/-- The one-dimensional representation `g ↦ χ(g)` of a character `χ : G → kˣ`. -/
def charRep {G : Type v} [Group G] (χ : G →* kˣ) : Representation k G k where
  toFun g := (χ g : k) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

/-- The Jordan block representation `t ↦ [[1, t], [0, 1]]` of the additive group of `k`. -/
def jordanRep : Representation k (Multiplicative k) (Fin 2 → k) where
  toFun t := Matrix.toLin' !![1, t.toAdd; 0, 1]
  map_one' := by
    have : !![(1 : k), (1 : Multiplicative k).toAdd; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this, Matrix.toLin'_one]; rfl
  map_mul' s t := by
    show _ = Matrix.toLin' _ ∘ₗ Matrix.toLin' _
    rw [← Matrix.toLin'_mul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- The tautological representation of `GL(k²)` on `k²`. -/
def tautRep : Representation k (Module.End k (Fin 2 → k))ˣ (Fin 2 → k) := Units.coeHom _

/-- The representation of a character on `k` is triangular. -/
theorem isTriangular_charRep {G : Type v} [Group G] (χ : G →* kˣ) : (charRep χ).IsTriangular :=
  ⟨1, Module.Basis.singleton (Fin 1) k, fun _ i j h => absurd h (by simp [Subsingleton.elim i j])⟩

/-- The tautological representation of `GL(k²)` is not triangular: no line is stable. -/
theorem not_isTriangular_tautRep : ¬ (tautRep (k := k)).IsTriangular := by
  rintro ⟨n, b, h⟩
  have hn : n = 2 := by simpa using (Module.finrank_eq_card_basis b).symm
  subst hn
  let e := b.equiv b (Equiv.swap 0 1)
  let u : (Module.End k (Fin 2 → k))ˣ :=
    ⟨e.toLinearMap, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
      LinearMap.ext e.symm_apply_apply⟩
  have h10 := h u (i := 1) (j := 0) (by decide)
  rw [LinearMap.toMatrix_apply] at h10
  simp [tautRep, u, e] at h10

/-- The Jordan block representation of `(k, +)` is unipotent. -/
theorem isUnipotent_jordanRep : (jordanRep (k := k)).IsUnipotent := by
  refine ⟨2, Pi.basisFun k (Fin 2), fun t => ?_⟩
  simp only [jordanRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> simp

/-- A character with `χ(g) ≠ 1` gives a representation that is not unipotent. -/
theorem not_isUnipotent_charRep {G : Type v} [Group G] (χ : G →* kˣ) (g : G)
    (hg : (χ g : k) ≠ 1) : ¬ (charRep χ).IsUnipotent := by
  rintro ⟨n, b, h⟩
  have hn : n = 1 := by simpa using (Module.finrank_eq_card_basis b).symm
  subst hn
  have h00 := (h g).2 0
  rw [LinearMap.toMatrix_apply] at h00
  have hr : b.repr (charRep χ g (b 0)) 0 = χ g := by
    simp only [charRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same]
    rw [smul_eq_mul, mul_one]
  exact hg (hr ▸ h00)

/-- A unipotent representation sends an element of order at most two to `1` when `2 ≠ 0`. -/
theorem IsUnipotent.eq_one {G : Type v} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsUnipotent) (g₀ : G) (hg : g₀ * g₀ = 1)
    (h2 : (2 : k) ≠ 0) : ρ g₀ = 1 := by
  obtain ⟨n, b, h⟩ := hρ
  set M := LinearMap.toMatrix b b (ρ g₀) with hMdef
  have hMM : M * M = 1 := by
    rw [hMdef, ← LinearMap.toMatrix_mul, ← map_mul, hg, map_one, LinearMap.toMatrix_one]
  have hd : ∀ i, M i i = 1 := (h g₀).2
  have hchar : M.charpoly = (X - 1 : k[X]) ^ n := by
    rw [Matrix.charpoly_of_isUpperTriangular M (h g₀).1]
    simp [hd]
  have hnil : IsNilpotent (M - 1) := ⟨n, by simpa [hchar] using Matrix.aeval_self_charpoly M⟩
  have hu : IsUnit (2 + (M - 1)) := by
    refine hnil.isUnit_add_left_of_commute ?_ (Commute.ofNat_right _ 2)
    rw [show (2 : Matrix (Fin n) (Fin n) k) = algebraMap k _ 2 from (map_ofNat _ 2).symm]
    exact (IsUnit.mk0 (2 : k) h2).map _
  have hzero : (M - 1) * (2 + (M - 1)) = 0 := by
    have : (M - 1) * (2 + (M - 1)) = M * M - 1 := by noncomm_ring
    rw [this, hMM, sub_self]
  have hM1 : M = 1 := sub_eq_zero.1 ((hu.mul_left_eq_zero).1 hzero)
  exact (LinearMap.toMatrix b b).injective (by rw [LinearMap.toMatrix_one]; exact hM1)

/-- The diagonal of a product of upper triangular matrices is the product of the
diagonals. -/
theorem diag_mul_of_isUpperTriangular {n : ℕ} {A B : Matrix (Fin n) (Fin n) k}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · simp

/-- An upper triangular matrix with ones on the diagonal and `M * M = 1` is `1` when
`2 ≠ 0`. -/
theorem eq_one_of_unitriangular {n : ℕ} {M : Matrix (Fin n) (Fin n) k}
    (hM : M.IsUpperTriangular) (hd : ∀ i, M i i = 1) (hMM : M * M = 1) (h2 : (2 : k) ≠ 0) :
    M = 1 := by
  have hchar : M.charpoly = (X - 1 : k[X]) ^ n := by
    rw [Matrix.charpoly_of_isUpperTriangular M hM]
    simp [hd]
  have hnil : IsNilpotent (M - 1) := ⟨n, by simpa [hchar] using Matrix.aeval_self_charpoly M⟩
  have hu : IsUnit (2 + (M - 1)) := by
    refine hnil.isUnit_add_left_of_commute ?_ (Commute.ofNat_right _ 2)
    rw [show (2 : Matrix (Fin n) (Fin n) k) = algebraMap k _ 2 from (map_ofNat _ 2).symm]
    exact (IsUnit.mk0 (2 : k) h2).map _
  have hzero : (M - 1) * (2 + (M - 1)) = 0 := by
    have : (M - 1) * (2 + (M - 1)) = M * M - 1 := by noncomm_ring
    rw [this, hMM, sub_self]
  exact sub_eq_zero.1 ((hu.mul_left_eq_zero).1 hzero)

/-- A triangular representation sends a commutator `c` with `c² = 1` to `1` when `2 ≠ 0`: the
diagonal of `ρ c` is `1`. -/
theorem IsTriangular.eq_one_of_commutator {G : Type v} [Group G] {V : Type*} [AddCommGroup V]
    [Module k V] {ρ : Representation k G V} (hρ : ρ.IsTriangular) (a b : G)
    (hg : a * b * a⁻¹ * b⁻¹ * (a * b * a⁻¹ * b⁻¹) = 1) (h2 : (2 : k) ≠ 0) :
    ρ (a * b * a⁻¹ * b⁻¹) = 1 := by
  obtain ⟨n, e, h⟩ := hρ
  have hmul : ∀ x y : G, LinearMap.toMatrix e e (ρ (x * y)) =
      LinearMap.toMatrix e e (ρ x) * LinearMap.toMatrix e e (ρ y) := fun x y => by
    rw [map_mul, LinearMap.toMatrix_mul]
  have hd : ∀ x y : G, ∀ i, LinearMap.toMatrix e e (ρ (x * y)) i i =
      LinearMap.toMatrix e e (ρ x) i i * LinearMap.toMatrix e e (ρ y) i i := fun x y i => by
    rw [hmul, diag_mul_of_isUpperTriangular (h x) (h y)]
  have hinv : ∀ x : G, ∀ i,
      LinearMap.toMatrix e e (ρ x) i i * LinearMap.toMatrix e e (ρ x⁻¹) i i = 1 := fun x i => by
    rw [← hd x x⁻¹ i, mul_inv_cancel, map_one, LinearMap.toMatrix_one, Matrix.one_apply_eq]
  have hMM : LinearMap.toMatrix e e (ρ (a * b * a⁻¹ * b⁻¹)) *
      LinearMap.toMatrix e e (ρ (a * b * a⁻¹ * b⁻¹)) = 1 := by
    rw [← hmul, hg, map_one, LinearMap.toMatrix_one]
  have hdiag : ∀ i, LinearMap.toMatrix e e (ρ (a * b * a⁻¹ * b⁻¹)) i i = 1 := fun i => by
    rw [hd, hd, hd]
    linear_combination (LinearMap.toMatrix e e (ρ b) i i * LinearMap.toMatrix e e (ρ b⁻¹) i i) *
      hinv a i + hinv b i
  have hM1 := eq_one_of_unitriangular (h _) hdiag hMM h2
  exact (LinearMap.toMatrix e e).injective (by rw [LinearMap.toMatrix_one]; exact hM1)

/-- In characteristic `2`, a semisimple representation sends a central `g₀` with `g₀² = 1` to `1`:
a complement of the fixed subspace of `g₀` is killed by `(ρ g₀ - 1)`, whose square is `0`. -/
theorem eq_one_of_isSemisimpleRepresentation [CharP k 2] {G : Type v} [Group G] {V : Type*}
    [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hρ : ρ.IsSemisimpleRepresentation) (g₀ : G) (hc : ∀ g, g * g₀ = g₀ * g)
    (hg : g₀ * g₀ = 1) : ρ g₀ = 1 := by
  have hTT : ∀ v, ρ g₀ (ρ g₀ v - v) - (ρ g₀ v - v) = 0 := fun v => by
    have hvv : ρ g₀ (ρ g₀ v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, hg, map_one, Module.End.one_apply]
    have h2 : (2 : k) • (v - ρ g₀ v) = 0 := by rw [CharTwo.two_eq_zero, zero_smul]
    rw [map_sub, hvv, ← h2, two_smul]; abel
  let W : Subrepresentation ρ := ⟨LinearMap.ker (ρ g₀ - 1), fun g v hv => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv ⊢
    rw [← Module.End.mul_apply, ← map_mul, ← hc, map_mul, Module.End.mul_apply, hv]⟩
  have hW : ∀ v, v ∈ W.toSubmodule ↔ ρ g₀ v - v = 0 := fun v => by
    simp [W, LinearMap.mem_ker]
  obtain ⟨W', hc'⟩ := exists_isCompl W
  have hmem : ∀ v, v ∈ W.toSubmodule → v ∈ W'.toSubmodule → v = 0 := fun v h h' => by
    have : v ∈ (W ⊓ W').toSubmodule := ⟨h, h'⟩
    rw [hc'.inf_eq_bot] at this
    exact (Submodule.mem_bot k).1 this
  have hW' : ∀ w ∈ W'.toSubmodule, w = 0 := fun w hw => by
    have hT : ρ g₀ w - w = 0 := hmem _ ((hW _).2 (hTT w))
      (W'.toSubmodule.sub_mem (W'.apply_mem_toSubmodule g₀ hw) hw)
    exact hmem w ((hW w).2 hT) hw
  ext v
  have hv : v ∈ (W ⊔ W').toSubmodule := by rw [hc'.sup_eq_top]; trivial
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
  rw [hW' y hy, add_zero]
  exact sub_eq_zero.1 ((hW x).1 hx)

/-- The unit of `End(k²)` given by an involutive matrix. -/
def involutionUnit (M : Matrix (Fin 2) (Fin 2) k) (hM : M * M = 1) :
    (Module.End k (Fin 2 → k))ˣ :=
  ⟨Matrix.toLin' M, Matrix.toLin' M,
    by rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hM, Matrix.toLin'_one]; rfl,
    by rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hM, Matrix.toLin'_one]; rfl⟩

/-- `-1 ∈ GL(k²)` is the commutator of the coordinate swap and `diag(1, -1)`. -/
theorem commutator_swap_diag :
    let a := involutionUnit !![0, 1; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    let b := involutionUnit !![1, 0; 0, -1] (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    a * b * a⁻¹ * b⁻¹ = (-1 : (Module.End k (Fin 2 → k))ˣ) := by
  intro a b
  ext v i
  fin_cases v <;> fin_cases i <;>
    simp [a, b, involutionUnit, Units.inv_mk, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

variable (k) {G : Type v} [Group G]

/-- The empty class of representations gives the constants: `Coend` of nothing is `k`. -/
theorem coefficientAlgebra_false : coefficientAlgebra k G (fun _ _ _ _ => False) = ⊥ := by
  simp [coefficientAlgebra]

/-- Every matrix coefficient of a finite-dimensional representation in the class lies in the
algebra. -/
theorem coefficient_mem_coefficientAlgebra
    (P : ∀ (V : Type u) [AddCommGroup V] [Module k V], Representation k G V → Prop)
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (hP : P V ρ) (φ : Module.Dual k V) (v : V) :
    (fun g => φ (ρ g v)) ∈ coefficientAlgebra k G P :=
  Algebra.subset_adjoin ⟨V, _, _, ρ, inferInstance, hP, φ, v, rfl⟩

/-- A character is the matrix coefficient `g ↦ id(χ(g) · 1)` of `charRep χ`. -/
theorem charRep_coeff (χ : G →* kˣ) :
    (fun g => (χ g : k)) = fun g => (LinearMap.id : Module.Dual k k) (charRep χ g 1) := by
  funext g; simp [charRep]

/-- Every character `χ : G → kˣ` is a function on the proalgebraic completion. -/
theorem char_mem_proalgebraicCompletionRing (χ : G →* kˣ) :
    (fun g => (χ g : k)) ∈ proalgebraicCompletionRing k G := by
  rw [charRep_coeff]; exact coefficient_mem_coefficientAlgebra k _ _ True.intro _ _

/-- The matrix entry `g ↦ g₁₀` of `GL(k²)` is a function on its proalgebraic completion. -/
theorem tautEntry_mem_proalgebraicCompletionRing :
    (fun g : (Module.End k (Fin 2 → k))ˣ => (g : Module.End k (Fin 2 → k)) (Pi.single 0 1) 1) ∈
      proalgebraicCompletionRing k (Module.End k (Fin 2 → k))ˣ :=
  coefficient_mem_coefficientAlgebra k _ tautRep True.intro (LinearMap.proj 1) (Pi.single 0 1)

/-- For a finite group with `|G|` invertible in `k` (Maschke), every representation is
semisimple: the proreductive and proalgebraic completions agree. -/
theorem proreductiveCompletionRing_eq_of_finite [Finite G] [NeZero (Nat.card G : k)] :
    proreductiveCompletionRing k G = proalgebraicCompletionRing k G := by
  simp only [proreductiveCompletionRing, proalgebraicCompletionRing, coefficientAlgebra]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, true_and]
  constructor
  · rintro ⟨V, _, _, ρ, hfd, -, hf⟩; exact ⟨V, _, _, ρ, hfd, hf⟩
  · rintro ⟨V, _, _, ρ, hfd, hf⟩
    exact ⟨V, _, _, ρ, hfd, (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).2
      inferInstance, hf⟩

/-- A one-dimensional representation is semisimple; so every character is a function on the
proreductive completion. -/
theorem char_mem_proreductiveCompletionRing (χ : G →* kˣ) :
    (fun g => (χ g : k)) ∈ proreductiveCompletionRing k G := by
  rw [charRep_coeff]
  refine coefficient_mem_coefficientAlgebra k _ _ ?_ _ _
  refine ⟨fun W => ?_⟩
  rcases eq_bot_or_eq_top W.toSubmodule with hW | hW
  · refine ⟨⊤, ?_⟩
    rw [show W = ⊥ from Subrepresentation.toSubmodule_injective hW]; exact isCompl_bot_top
  · refine ⟨⊥, ?_⟩
    rw [show W = ⊤ from Subrepresentation.toSubmodule_injective hW]; exact isCompl_top_bot

/-- Every character is a function on the prosolvable completion. -/
theorem char_mem_prosolvableCompletionRing (χ : G →* kˣ) :
    (fun g => (χ g : k)) ∈ prosolvableCompletionRing k G := by
  rw [charRep_coeff]
  exact coefficient_mem_coefficientAlgebra k _ _ (isTriangular_charRep χ) _ _

/-- The coordinate `t` is the `(0, 1)` matrix coefficient of `jordanRep`. -/
theorem jordanRep_coeff :
    (fun t : Multiplicative k => t.toAdd) =
      fun t => (LinearMap.proj 0 : Module.Dual k (Fin 2 → k)) (jordanRep t (Pi.single 1 1)) := by
  funext t; simp [jordanRep, Matrix.toLin'_apply]

/-- The coordinate `t` of `(k, +)` is a function on its prosolvable completion. -/
theorem toAdd_mem_prosolvableCompletionRing :
    (fun t : Multiplicative k => t.toAdd) ∈ prosolvableCompletionRing k (Multiplicative k) := by
  rw [jordanRep_coeff]
  obtain ⟨n, b, h⟩ := isUnipotent_jordanRep (k := k)
  exact coefficient_mem_coefficientAlgebra k _ _ ⟨n, b, fun g => (h g).1⟩ _ _

/-- The coordinate `t` of `(k, +)` is a function on its prounipotent completion. -/
theorem toAdd_mem_prounipotentCompletionRing :
    (fun t : Multiplicative k => t.toAdd) ∈ prounipotentCompletionRing k (Multiplicative k) := by
  rw [jordanRep_coeff]
  exact coefficient_mem_coefficientAlgebra k _ _ isUnipotent_jordanRep _ _

/-- If `g₀² = 1` and `2 ≠ 0` in `k`, every function on the prounipotent completion takes the same
value at `g₀` and at `1`: a sign character is not one. -/
theorem prounipotentCompletionRing_apply_eq (g₀ : G) (hg : g₀ * g₀ = 1) (h2 : (2 : k) ≠ 0)
    {f : G → k} (hf : f ∈ prounipotentCompletionRing k G) : f g₀ = f 1 := by
  have hle : prounipotentCompletionRing k G ≤
      AlgHom.equalizer (Pi.evalAlgHom k (fun _ => k) g₀) (Pi.evalAlgHom k (fun _ => k) 1) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨V, _, _, ρ, -, hρ, φ, v, rfl⟩
    simp [hρ.eq_one g₀ hg h2]
  exact hle hf

/-- In characteristic `2`, if `g₀` is central with `g₀² = 1`, every function on the proreductive
completion takes the same value at `g₀` and at `1`. -/
theorem proreductiveCompletionRing_apply_eq [CharP k 2] (g₀ : G) (hc : ∀ g, g * g₀ = g₀ * g)
    (hg : g₀ * g₀ = 1) {f : G → k} (hf : f ∈ proreductiveCompletionRing k G) : f g₀ = f 1 := by
  have hle : proreductiveCompletionRing k G ≤
      AlgHom.equalizer (Pi.evalAlgHom k (fun _ => k) g₀) (Pi.evalAlgHom k (fun _ => k) 1) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨V, _, _, ρ, -, hρ, φ, v, rfl⟩
    simp [eq_one_of_isSemisimpleRepresentation hρ g₀ hc hg]
  exact hle hf

/-- The coordinate `t` of `(k, +)`, the `(0, 1)` coefficient of `jordanRep`, is a function on its
proalgebraic completion. -/
theorem toAdd_mem_proalgebraicCompletionRing :
    (fun t : Multiplicative k => t.toAdd) ∈ proalgebraicCompletionRing k (Multiplicative k) := by
  rw [jordanRep_coeff]
  exact coefficient_mem_coefficientAlgebra k _ _ True.intro _ _

/-- Over `ZMod 2`, the coordinate of `ℤ/2` (in the proalgebraic completion) is not a function on
the proreductive completion: it separates the generator from `1`. -/
theorem toAdd_notMem_proreductiveCompletionRing_zmod_two :
    (fun t : Multiplicative (ZMod 2) => t.toAdd) ∉
      proreductiveCompletionRing (ZMod 2) (Multiplicative (ZMod 2)) := fun h => by
  have := proreductiveCompletionRing_apply_eq (ZMod 2) (Multiplicative.ofAdd (1 : ZMod 2))
    (fun _ => mul_comm _ _) (by decide) h
  exact absurd this (by decide)

/-- If a commutator `c = a b a⁻¹ b⁻¹` has `c² = 1` and `2 ≠ 0` in `k`, every function on the
prosolvable completion takes the same value at `c` and at `1`. -/
theorem prosolvableCompletionRing_apply_commutator_eq (a b : G)
    (hg : a * b * a⁻¹ * b⁻¹ * (a * b * a⁻¹ * b⁻¹) = 1) (h2 : (2 : k) ≠ 0) {f : G → k}
    (hf : f ∈ prosolvableCompletionRing k G) : f (a * b * a⁻¹ * b⁻¹) = f 1 := by
  have hle : prosolvableCompletionRing k G ≤
      AlgHom.equalizer (Pi.evalAlgHom k (fun _ => k) (a * b * a⁻¹ * b⁻¹))
        (Pi.evalAlgHom k (fun _ => k) 1) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨V, _, _, ρ, -, hρ, φ, v, rfl⟩
    simp [hρ.eq_one_of_commutator a b hg h2]
  exact hle hf

/-- The matrix entry `g ↦ g₀₀` of `GL(k²)` is a function on its proalgebraic completion. -/
theorem tautDiagEntry_mem_proalgebraicCompletionRing :
    (fun g : (Module.End k (Fin 2 → k))ˣ => (g : Module.End k (Fin 2 → k)) (Pi.single 0 1) 0) ∈
      proalgebraicCompletionRing k (Module.End k (Fin 2 → k))ˣ :=
  coefficient_mem_coefficientAlgebra k _ tautRep True.intro (LinearMap.proj 0) (Pi.single 0 1)

/-- If `2 ≠ 0`, the matrix entry `g ↦ g₀₀` of `GL(k²)` is not a function on the prosolvable
completion: it takes `-1` at the commutator `-1` of the swap and `diag(1, -1)`, and `1` at `1`. -/
theorem tautDiagEntry_notMem_prosolvableCompletionRing (h2 : (2 : k) ≠ 0) :
    (fun g : (Module.End k (Fin 2 → k))ˣ => (g : Module.End k (Fin 2 → k)) (Pi.single 0 1) 0) ∉
      prosolvableCompletionRing k (Module.End k (Fin 2 → k))ˣ := fun h => by
  have hc := commutator_swap_diag (k := k)
  have := prosolvableCompletionRing_apply_commutator_eq k _ _
    (by rw [hc]; exact Units.ext (by simp)) h2 h
  rw [hc] at this
  simp at this
  exact h2 (by linear_combination -this)

end Representation

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

open LieModule UniversalEnvelopingAlgebra

variable (k : Type u) [Field k]

/-- A one-dimensional module is triangular. -/
theorem isTriangular_of_finrank_eq_one (g : Type v) [LieRing g] [LieAlgebra k g] (V : Type*)
    [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V] [FiniteDimensional k V]
    (hV : Module.finrank k V = 1) : LieModule.IsTriangular k g V :=
  ⟨1, Module.finBasisOfFinrankEq k V hV, fun _ i j h => absurd h (by simp [Subsingleton.elim i j])⟩

/-- The natural module `k²` of `𝔤𝔩(k²)` is not triangular. -/
theorem not_isTriangular_natural :
    ¬ LieModule.IsTriangular k (Module.End k (Fin 2 → k)) (Fin 2 → k) := by
  rintro ⟨n, b, h⟩
  have hn : n = 2 := by simpa using (Module.finrank_eq_card_basis b).symm
  subst hn
  have h10 := h (b.equiv b (Equiv.swap 0 1)).toLinearMap (i := 1) (j := 0) (by decide)
  rw [LinearMap.toMatrix_apply] at h10
  simp [LieModule.toEnd_module_end] at h10

variable (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The empty class of modules gives the constants: `Coend` of nothing is `k`. -/
theorem coefficientSpace_false : coefficientSpace k g (fun _ _ _ _ _ => False) = ⊥ := by
  simp [coefficientSpace]

/-- Every matrix coefficient of a finite-dimensional module in the class lies in the algebra. -/
theorem coefficient_mem_coefficientSpace
    (P : ∀ (V : Type u) [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V], Prop)
    {V : Type u} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
    [FiniteDimensional k V] (hP : P V) (φ : Module.Dual k V) (v : V) :
    WithConv.toConv (φ ∘ₗ LinearMap.applyₗ v ∘ₗ (lift k (toEnd k g V)).toLinearMap) ∈
      coefficientSpace k g P :=
  Algebra.subset_adjoin ⟨V, _, _, _, _, inferInstance, hP, φ, v, fun _ => rfl⟩

/-- Every coefficient of every finite-dimensional module is a function on `ĝ^alg`. -/
theorem coefficient_mem_proalgebraicCompletionCoend {V : Type u} [AddCommGroup V] [Module k V]
    [LieRingModule g V] [LieModule k g V] [FiniteDimensional k V] (φ : Module.Dual k V) (v : V) :
    WithConv.toConv (φ ∘ₗ LinearMap.applyₗ v ∘ₗ (lift k (toEnd k g V)).toLinearMap) ∈
      proalgebraicCompletionCoend k g :=
  coefficient_mem_coefficientSpace k g _ trivial φ v

/-- A module whose Lie submodules are `⊥` or `⊤` is semisimple. -/
theorem complementedLattice_of_bot_or_top {V : Type*} [AddCommGroup V] [Module k V]
    [LieRingModule g V] [LieModule k g V] (h : ∀ W : LieSubmodule k g V, W = ⊥ ∨ W = ⊤) :
    ComplementedLattice (LieSubmodule k g V) :=
  ⟨fun W => (h W).elim (fun hW => ⟨⊤, hW ▸ isCompl_bot_top⟩)
    (fun hW => ⟨⊥, hW ▸ isCompl_top_bot⟩)⟩

/-- The coefficients of the (irreducible) natural module of `𝔤𝔩(k²)` are functions on `ĝ^red`. -/
theorem natural_coefficient_mem_proreductiveCompletionCoend (φ : Module.Dual k (Fin 2 → k))
    (v : Fin 2 → k) :
    WithConv.toConv (φ ∘ₗ LinearMap.applyₗ v ∘ₗ
      (lift k (toEnd k (Module.End k (Fin 2 → k)) (Fin 2 → k))).toLinearMap) ∈
      proreductiveCompletionCoend k (Module.End k (Fin 2 → k)) := by
  refine coefficient_mem_coefficientSpace k _ _ ?_ φ v
  refine complementedLattice_of_bot_or_top k _ fun W => ?_
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨w, hwW, hw⟩ := (Submodule.ne_bot_iff W.toSubmodule).1
    (fun h => hW ((LieSubmodule.toSubmodule_eq_bot _).1 h))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual k (Fin 2 → k), ψ w ≠ 0 := by
    by_contra! hc; exact hw ((Module.forall_dual_apply_eq_zero_iff k w).1 hc)
  rw [eq_top_iff]
  intro u _
  have : ⁅(ψ w)⁻¹ • ψ.smulRight u, w⁆ ∈ W := W.lie_mem hwW
  simpa [Module.End.lie_apply, smul_smul, inv_mul_cancel₀ hψ] using this

/-- A one-dimensional module is semisimple; its coefficients are functions on `ĝ^red`. -/
theorem coefficient_mem_proreductiveCompletionCoend_of_finrank_eq_one {V : Type u}
    [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V] [FiniteDimensional k V]
    (hV : Module.finrank k V = 1) (φ : Module.Dual k V) (v : V) :
    WithConv.toConv (φ ∘ₗ LinearMap.applyₗ v ∘ₗ (lift k (toEnd k g V)).toLinearMap) ∈
      proreductiveCompletionCoend k g := by
  refine coefficient_mem_coefficientSpace k g _ ?_ φ v
  have : IsSimpleModule k V := (isSimpleModule_iff_finrank_eq_one).2 hV
  refine complementedLattice_of_bot_or_top k g fun W => ?_
  rcases eq_bot_or_eq_top W.toSubmodule with h | h
  · exact Or.inl ((LieSubmodule.toSubmodule_eq_bot _).1 h)
  · exact Or.inr ((LieSubmodule.toSubmodule_eq_top _).1 h)

/-- A one-dimensional module is triangular; its coefficients are functions on `ĝ^tr`. -/
theorem coefficient_mem_prosolvableCompletionCoend_of_finrank_eq_one {V : Type u}
    [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V] [FiniteDimensional k V]
    (hV : Module.finrank k V = 1) (φ : Module.Dual k V) (v : V) :
    WithConv.toConv (φ ∘ₗ LinearMap.applyₗ v ∘ₗ (lift k (toEnd k g V)).toLinearMap) ∈
      prosolvableCompletionCoend k g :=
  coefficient_mem_coefficientSpace k g _ (isTriangular_of_finrank_eq_one k g V hV) φ v

/-- `ι x` is primitive in `U(𝔤)`. -/
theorem comul_ι (x : g) :
    Coalgebra.comul (R := k) (ι k x) = ι k x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ι k x :=
  lift_ι_apply k (primitiveLieHom k g) x

/-- The counit vanishes on `ι x`. -/
theorem counit_ι (x : g) : Coalgebra.counit (R := k) (ι k x) = 0 :=
  lift_ι_apply k (0 : g →ₗ⁅k⁆ k) x

/-- The functionals vanishing on all large powers of `ι x` form a subalgebra of the
convolution algebra `U(𝔤)*`. -/
def eventuallyZero (x : g) :
    Subalgebra k (WithConv (Module.Dual k (UniversalEnvelopingAlgebra k g))) where
  carrier := {f | ∃ N, ∀ m ≥ N, f (ι k x ^ m) = 0}
  mul_mem' := by
    rintro f f' ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨N + N', fun m hm => ?_⟩
    have hc : Commute (ι k x ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) (1 ⊗ₜ[k] ι k x) := by
      simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]
    change LinearMap.mul' k k
      (TensorProduct.map f.ofConv f'.ofConv (Coalgebra.comul (ι k x ^ m))) = 0
    rw [Bialgebra.comul_pow, comul_ι, hc.add_pow, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, ← nsmul_eq_mul', map_nsmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
    rcases le_or_gt N i with h | h
    · rw [hN i h, zero_mul, smul_zero]
    · rw [hN' (m - i) (by omega), mul_zero, smul_zero]
  add_mem' := by
    rintro f f' ⟨N, hN⟩ ⟨N', hN'⟩
    exact ⟨max N N', fun m hm => by
      change f.ofConv _ + f'.ofConv _ = 0
      rw [hN m (le_of_max_le_left hm), hN' m (le_of_max_le_right hm), add_zero]⟩
  algebraMap_mem' c := ⟨1, fun m hm => by
    rw [LinearMap.convAlgebraMap_apply, Bialgebra.counit_pow, counit_ι, zero_pow (by omega)]
    simp⟩

/-- The commutator of two upper triangular matrices is nilpotent. -/
theorem commutator_pow_eq_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) k}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) : (A * B - B * A) ^ n = 0 := by
  have hdiag : ∀ (A B : Matrix (Fin n) (Fin n) k), A.IsUpperTriangular → B.IsUpperTriangular →
      ∀ i, (A * B) i i = A i i * B i i := by
    intro A B hA hB i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · rw [hA h, zero_mul]
      · rw [hB h, mul_zero]
    · simp
  have hC : (A * B - B * A).IsUpperTriangular := (hA.mul hB).sub (hB.mul hA)
  have hchar : (A * B - B * A).charpoly = X ^ n := by
    rw [Matrix.charpoly_of_isUpperTriangular _ hC]
    simp [Matrix.sub_apply, hdiag A B hA hB, hdiag B A hB hA, mul_comm]
  simpa [hchar] using Matrix.aeval_self_charpoly (A * B - B * A)

/-- On `ĝ^tr`, every function vanishes on all large powers of every bracket `⁅x, y⁆`: the
natural module of `𝔤𝔩(k²)` (where `⁅E₁₂, E₂₁⁆` acts by `diag(1, -1)`) contributes nothing. -/
theorem prosolvableCompletionCoend_eventually_zero (x y : g) :
    ∀ f ∈ prosolvableCompletionCoend k g, ∃ N, ∀ m ≥ N, f (ι k ⁅x, y⁆ ^ m) = 0 := by
  refine fun f hf => Algebra.adjoin_le (S := eventuallyZero k g ⁅x, y⁆) ?_ hf
  rintro f ⟨V, _, _, _, _, -, ⟨n, b, h⟩, φ, v, hf⟩
  refine ⟨n, fun m hm => ?_⟩
  have hpow : toEnd k g V ⁅x, y⁆ ^ n = 0 := by
    have hT : ∀ F, LinearMap.toMatrixAlgEquiv b F = LinearMap.toMatrix b b F := fun F => by
      ext i j; rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
    apply (LinearMap.toMatrixAlgEquiv b).injective
    rw [map_pow, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul,
      map_zero]
    simp only [hT]
    exact commutator_pow_eq_zero k (h x) (h y)
  rw [hf, map_pow, lift_ι_apply, pow_eq_zero_of_le hm hpow]
  simp

/-- On `ĝ^unip`, every function vanishes on all large powers of every `x ∈ 𝔤`: a character with
`x ↦ c ≠ 0` contributes nothing. -/
theorem prounipotentCompletionCoend_eventually_zero (x : g) :
    ∀ f ∈ prounipotentCompletionCoend k g, ∃ N, ∀ m ≥ N, f (ι k x ^ m) = 0 := by
  refine fun f hf => Algebra.adjoin_le (S := eventuallyZero k g x) ?_ hf
  rintro f ⟨V, _, _, _, _, -, hV, φ, v, hf⟩
  obtain ⟨N, hN⟩ := LieModule.exists_forall_pow_toEnd_eq_zero k g V
  refine ⟨N, fun m hm => ?_⟩
  rw [hf, map_pow, lift_ι_apply, pow_eq_zero_of_le hm (hN x)]
  simp

/-- The coefficients of a nilpotent module (e.g. the adjoint module of a nilpotent Lie algebra)
are functions on `ĝ^unip`. -/
theorem coefficient_mem_prounipotentCompletionCoend {V : Type u} [AddCommGroup V] [Module k V]
    [LieRingModule g V] [LieModule k g V] [FiniteDimensional k V] [LieModule.IsNilpotent g V]
    (φ : Module.Dual k V) (v : V) :
    WithConv.toConv (φ ∘ₗ LinearMap.applyₗ v ∘ₗ (lift k (toEnd k g V)).toLinearMap) ∈
      prounipotentCompletionCoend k g :=
  coefficient_mem_coefficientSpace k g _ ‹LieModule.IsNilpotent g V› φ v

/-- `U(𝔤)` is cocommutative, so convolution on `ĝ^tr` commutes: `O(ĝ^tr)` is a commutative ring
(and `Spec` of it can be formed). -/
theorem prosolvableCompletionCoend_mul_comm (f f' : prosolvableCompletionCoend k g) :
    f * f' = f' * f :=
  mul_comm f f'

end LieAlgebra

namespace LieAlgebra

open TensorProduct

/-- Agreement of the alias: `IsPrimitiveElem R x` is EGNO's condition `Δ(x) = x ⊗ 1 + 1 ⊗ x`,
and then `x` lies in `Prim(H) = Bialgebra.primitives R H`.
Catalogue: qt-def-primitive-element-of-a-bialgebra. -/
theorem isPrimitiveElem_agreement {R : Type*} {H : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] (x : H) :
    IsPrimitiveElem R x ↔
      Coalgebra.comul (R := R) x = x ⊗ₜ[R] (1 : H) + (1 : H) ⊗ₜ[R] x ∧
        x ∈ Bialgebra.primitives R H := by
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  simp only [Bialgebra.primitives, LinearMap.mem_eqLocus, LinearMap.add_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply]
  exact h

/-- EGNO Example 5.5.1: every `x ∈ 𝔤 ⊂ U(𝔤)` is primitive for the coproduct of
`U(𝔤)` used for `Coend(F) ⊆ U(𝔤)*` above.
Catalogue: qt-def-primitive-element-of-a-bialgebra. -/
theorem isPrimitiveElem_ι_universalEnveloping (k : Type u) [Field k] (g : Type v) [LieRing g]
    [LieAlgebra k g] (x : g) :
    IsPrimitiveElem k (UniversalEnvelopingAlgebra.ι k x) ∧
      UniversalEnvelopingAlgebra.ι k x ∈
        Bialgebra.primitives k (UniversalEnvelopingAlgebra k g) := by
  have h : IsPrimitiveElem k (UniversalEnvelopingAlgebra.ι k x) := by
    change UniversalEnvelopingAlgebra.comulAlgHom k g (UniversalEnvelopingAlgebra.ι k x) = _
    simp [UniversalEnvelopingAlgebra.comulAlgHom, UniversalEnvelopingAlgebra.primitiveLieHom]
  exact ⟨h, ((isPrimitiveElem_agreement _).1 h).2⟩

end LieAlgebra
