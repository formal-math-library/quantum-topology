import Canon.RepresentationTheory.QuantumGroup.HabiroLe.GradingGroup
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

noncomputable section

open Set
open scoped commutatorElement

namespace QuantumGroup

section TensorGrading

variable {ι : Type*} {A : Matrix ι ι ℤ} {R U : Type*} (S : Type*) [CommRing R] [CommRing S]
  [Algebra R S] [Ring U] [Algebra S U] [Algebra R U] [IsScalarTower R S U]

/-- The `N`-grading of the scalars `C(v) = U_q^{⊗0}` induced by a `G`-grading `𝒰` of `U_q`:
`[C(v)]_n = {c ∈ C(v) | c · 1 ∈ [U_q]_n}` for `n ∈ N = ⟨v̇⟩`, i.e. `[C(v)]_{v̇^k} = v^k C(q)`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §6.2.1, unnumbered.
Catalogue: qt-def-the-g-m-grading-of-u-q-m. -/
def scalarGradedPiece (𝒰 : GradingGroup A → Submodule R U) (n : GradingGroup.centralSubgroup A) :
    Submodule R S :=
  (𝒰 n).comap (IsScalarTower.toAlgHom R S U).toLinearMap

/-- The `G^{⊗m}`-graded piece `[U^{⊗m}]_x` of `U^{⊗m} = U ⊗_{C(v)} ⋯ ⊗_{C(v)} U`, `x ∈ G^{⊗m}`:
the `C(q)`-span of `c · (u₁ ⊗ ⋯ ⊗ u_m)` with `c ∈ [C(v)]_n`, `u_i ∈ [U]_{g_i}`, over all
representatives `x = n ⊗ g₁ ⊗ ⋯ ⊗ g_m`. For `m ≥ 1` this is `[U]_{g₁} ⊗ ⋯ ⊗ [U]_{g_m}`; for
`m = 0` it is `[C(v)]_n`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §6.2.1, unnumbered.
Catalogue: qt-def-the-g-m-grading-of-u-q-m. -/
def tensorPowerGradedPiece (𝒰 : GradingGroup A → Submodule R U) (m : ℕ)
    (x : GradingGroup.TensorPower A m) : Submodule R (PiTensorProduct S fun _ : Fin m => U) :=
  ⨆ (p : GradingGroup.centralSubgroup A × (Fin m → GradingGroup A))
    (_ : (QuotientGroup.mk p : GradingGroup.TensorPower A m) = x),
    Submodule.span R {t | ∃ c ∈ scalarGradedPiece S 𝒰 p.1, ∃ y : Fin m → U,
      (∀ i, y i ∈ 𝒰 (p.2 i)) ∧ t = c • PiTensorProduct.tprod S y}

/-- The total `G`-graded piece `[U^{⊗m}]_g = Σ_{n g₁ ⋯ g_m = g} [U^{⊗m}]_{n ⊗ g₁ ⊗ ⋯ ⊗ g_m}`
(`n ∈ N`, product in `G` in the order `g₁, …, g_m`). For `m = 0` it is `[C(v)]_g` if `g ∈ N` and
`0` otherwise.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §6.2.2, unnumbered.
Catalogue: qt-def-total-g-grading-of-u-q-m-and-g-grading-preserving-maps. -/
def totalGradedPiece (𝒰 : GradingGroup A → Submodule R U) (m : ℕ) (g : GradingGroup A) :
    Submodule R (PiTensorProduct S fun _ : Fin m => U) :=
  ⨆ (p : GradingGroup.centralSubgroup A × (Fin m → GradingGroup A))
    (_ : (p.1 : GradingGroup A) * (List.ofFn p.2).prod = g),
    tensorPowerGradedPiece S 𝒰 m (QuotientGroup.mk p)

end TensorGrading

/-- A `T`-linear map `f : W → W'` (e.g. `U_h^{⊗n} → U_h^{⊗m}` over `C[[h]]`) preserves the
`G`-grading when `f([V_Z]_g) ⊆ [V'_Z]_g` for all `g`, where `[V_Z]_g = P g ∩ L` (e.g.
`[U_q^{⊗n}]_g ∩ U_Z^{⊗n}`) is carried into `W` by `j` (and `[V'_Z]_g` into `W'` by `j'`).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §6.2.2, unnumbered.
Catalogue: qt-def-total-g-grading-of-u-q-m-and-g-grading-preserving-maps. -/
def PreservesGrading {G R T V V' W W' : Type*} [CommRing R] [CommRing T] [AddCommGroup V]
    [Module R V] [AddCommGroup V'] [Module R V'] [AddCommGroup W] [Module T W] [AddCommGroup W']
    [Module T W'] (j : V →+ W) (j' : V' →+ W') (P : G → Submodule R V) (P' : G → Submodule R V')
    (L : AddSubgroup V) (L' : AddSubgroup V') (f : W →ₗ[T] W') : Prop :=
  ∀ g, ∀ x ∈ P g, x ∈ L → ∃ y ∈ P' g, y ∈ L' ∧ f (j x) = j' y

namespace GradingGroup

variable {ι : Type*} (A : Matrix ι ι ℤ)

/-- The involutive automorphism `φ̇` of `G` matching the mirror automorphism `φ`: `φ̇(v̇) = v̇`,
`φ̇(K̇_α) = K̇_α`, `φ̇(ė_α) = v̇^{d_α} ė_α⁻¹` with `d_α = (α, α)/2 = A i i / 2`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §6.4, unnumbered.
Catalogue: qt-def-the-automorphism-of-g-compatible-with-the-mirror-automorphis. -/
def mirror : MulAut (GradingGroup A) :=
  have hr : ∀ r ∈ relations A, PresentedGroup.mk (relations A) r = 1 :=
    fun _ => PresentedGroup.one_of_mem
  have hc : ∀ g : GradingGroup A, Commute (vDot A) g := fun g => by
    have hg : g ∈ Subgroup.closure (range (PresentedGroup.of (rels := relations A))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      have := hr _ (mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_union_left _ <| mem_union_right _ ⟨y, rfl⟩)
      rwa [map_commutatorElement, commutatorElement_eq_one_iff_commute] at this
    | one => exact Commute.one_right _
    | mul x y _ _ hx hy => exact hx.mul_right hy
    | inv x _ hx => exact hx.inv_right
  let f : GradingGroup A →* GradingGroup A := PresentedGroup.toGroup
    (f := fun x : Generator ι => match x with
      | .v => vDot A | .K i => kDot A i | .e i => vDot A ^ (A i i / 2) * (eDot A i)⁻¹) <| by
    have hz : ∀ (n : ℤ) (g : GradingGroup A), Commute (vDot A ^ n) g :=
      fun n g => (hc g).zpow_left n
    have h2 : vDot A ^ 2 = 1 := by
      have := hr _ (mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_union_left _ <| mem_singleton (FreeGroup.of (.v : Generator ι) ^ 2))
      rwa [map_pow] at this
    have hv : ∀ n : ℤ, vDot A ^ n * vDot A ^ n = 1 := fun n => by
      rw [← zpow_add, ← two_mul, zpow_mul, zpow_ofNat, h2, one_zpow]
    rintro r (((((rfl | ⟨x, rfl⟩) | ⟨i, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) <;>
      simp only [map_pow, map_mul, map_zpow, map_commutatorElement, FreeGroup.lift_apply_of]
    · exact h2
    · exact commutatorElement_eq_one_iff_commute.2 (hc _)
    · have := hr _ (mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_union_right _ ⟨i, rfl⟩)
      rwa [map_pow] at this
    · have := hr _ (mem_union_left _ <| mem_union_left _ <| mem_union_right _ ⟨(i, j), rfl⟩)
      rwa [map_commutatorElement] at this
    · have h := hr _ (mem_union_left _ <| mem_union_right _ ⟨(i, j), rfl⟩)
      simp only [map_mul, map_zpow, map_commutatorElement] at h
      change ⁅kDot A i, eDot A j⁆ * vDot A ^ (-A i j) = 1 at h
      rw [commutatorElement_mul_right_eq_mul_conj,
        commutatorElement_eq_one_iff_commute.2 (hz _ _).symm, one_mul, (hz _ _).mul_inv_cancel,
        commutatorElement_inv_right, ← commutatorElement_inv, inv_eq_of_mul_eq_one_right h,
        mul_assoc (eDot A j)⁻¹, (hz (-A i j) (eDot A j)).eq, inv_mul_cancel_left, hv]
    · have h := hr _ (mem_union_right _ ⟨(i, j), rfl⟩)
      simp only [map_mul, map_zpow, map_commutatorElement] at h
      change ⁅eDot A i, eDot A j⁆ * vDot A ^ (-A i j) = 1 at h
      rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_commute.2 (hz _ _),
        mul_one, (hz _ _).mul_inv_cancel, commutatorElement_mul_right_eq_mul_conj,
        commutatorElement_eq_one_iff_commute.2 (hz _ _).symm, one_mul, (hz _ _).mul_inv_cancel,
        commutatorElement_inv_left, commutatorElement_inv_left, eq_inv_of_mul_eq_one_left h,
        ← zpow_neg, mul_assoc (eDot A j)⁻¹, (hz _ (eDot A j)).eq, inv_mul_cancel_left,
        mul_assoc (eDot A i)⁻¹, (hz _ (eDot A i)).eq, inv_mul_cancel_left, neg_neg,
        ← zpow_add, add_neg_cancel, zpow_zero]
  have hf : f.comp f = MonoidHom.id _ := PresentedGroup.ext fun x => by
    cases x <;> simp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, vDot, kDot, eDot,
      PresentedGroup.toGroup.of, map_mul, map_inv, map_zpow, mul_inv_rev, inv_inv]
    exact ((hc _).zpow_left _).mul_inv_cancel_assoc
  MonoidHom.toMulEquiv f f hf hf

end GradingGroup

section IntegralCore

variable {R R' W : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [Ring W] [Algebra R' W]
  [Algebra R W] [IsScalarTower R R' W]

/-- The `A`-algebra `X_A = X_Z ∩ U_Z` (`A = ℤ[v^{±1}] → Ã`), for the `A`-form `U_Z` and the
`Ã`-algebra `X_Z` (inside `U_Z ⊗_A Ã`) given as subalgebras of a common ambient algebra `W`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, Remark 5.23.
Catalogue: qt-def-the-a-algebra-x-a-and-its-box-tensor-product. -/
def integralCore (UZ : Subalgebra R W) (XZ : Subalgebra R' W) : Subalgebra R W :=
  XZ.restrictScalars R ⊓ UZ

/-- The box tensor power `(X_A)^{⊠n} = X_Z^{⊗n} ∩ U_Z^{⊗n}` in `W^{⊗_Ã n}`: `X_Z^{⊗n}` is the
`Ã`-span and `U_Z^{⊗n}` the `A`-span of the pure tensors of elements of `X_Z`, resp. `U_Z`. Applied
to `X_Z^ev`, `U_Z^ev` it is `(X_A^ev)^{⊠n}`; `(X_A)^{⊠0} = A`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, Remark 5.23.
Catalogue: qt-def-the-a-algebra-x-a-and-its-box-tensor-product. -/
def integralCoreBoxPower (UZ : Subalgebra R W) (XZ : Subalgebra R' W) (n : ℕ) :
    Submodule R (PiTensorProduct R' fun _ : Fin n => W) :=
  (Submodule.span R' (range fun x : Fin n → XZ => PiTensorProduct.tprod R' fun i => (x i : W))
    ).restrictScalars R ⊓
    Submodule.span R (range fun x : Fin n → UZ => PiTensorProduct.tprod R' fun i => (x i : W))

end IntegralCore

end QuantumGroup
