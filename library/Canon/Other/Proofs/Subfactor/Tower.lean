import Canon.Other.Proofs.Subfactor.BasicConstruction

/-!
# The Jones tower

A Jones tower of a subfactor `N ⊂ M` is a sequence of II₁ factors `N = P₀ ⊂ M = P₁ ⊂ P₂ ⊂ ⋯` with
projections `e₁ ∈ P₂`, `e₂ ∈ P₃`, …, such that each `P_{n+2}` is the basic construction of
`P_n ⊂ P_{n+1}`.

## Main definitions

* `Canon.Subfactor.IsBasicConstruction N ι e`: a model of the basic construction of `N`.
* `Canon.Subfactor.JonesTower N`: a Jones tower of `N`.
* `Canon.Subfactor.JonesTower.projIn`: a Jones projection as an element of a later algebra.
-/

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

/-- A ⋆-algebra `P` with a map `ι : M → P` and an element `e` is a basic construction of `N ⊂ M`
if some injective ⋆-representation of `P` on `L²(M)` has the algebra `⟨M, e_N⟩` as its image, sends
`ι x` to the left multiplication by `x` and `e` to the Jones projection.
-/
def IsBasicConstruction {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
    (N : Subfactor M) {P : Type v} [CStarAlgebra P] (ι : M →⋆ₐ[ℂ] P) (e : P) : Prop :=
  ∃ φ : P →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M), Function.Injective φ ∧
    Set.range φ = (N.basicConstruction : Set (L2 M →L[ℂ] L2 M)) ∧
    (∀ x, φ (ι x) = leftMul x) ∧ φ e = N.jonesProjection

/-- A Jones tower `N = P₀ ⊂ M = P₁ ⊂ P₂ ⊂ ⋯` of a subfactor: II₁ factors, trace-preserving
inclusions, and Jones projections, each factor being the basic construction of the two before it.

-/
structure JonesTower {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
    (N : Subfactor M) : Type (u + 1) where
  /-- The algebras of the tower. -/
  obj : ℕ → Type u
  /-- Each algebra is a C⋆-algebra. -/
  [instCStarAlgebra : ∀ n, CStarAlgebra (obj n)]
  /-- Each algebra is a finite von Neumann algebra. -/
  [instFiniteVonNeumannAlgebra : ∀ n, FiniteVonNeumannAlgebra (obj n)]
  /-- Each algebra is a II₁ factor. -/
  [instIIOneFactor : ∀ n, IIOneFactor (obj n)]
  /-- The inclusion of each algebra in the next. -/
  incl : ∀ n, obj n →⋆ₐ[ℂ] obj (n + 1)
  /-- The inclusions preserve the trace. -/
  tr_incl : ∀ n x, tr (incl n x) = tr x
  /-- Each algebra, as a subfactor of the next. -/
  sub : ∀ n, Subfactor (obj (n + 1))
  /-- The subfactor is the image of the inclusion. -/
  coe_sub : ∀ n, (sub n : Set (obj (n + 1))) = Set.range (incl n)
  /-- The first algebra is `N`. -/
  iso₀ : N ≃⋆ₐ[ℂ] obj 0
  /-- The second algebra is `M`. -/
  iso₁ : M ≃⋆ₐ[ℂ] obj 1
  /-- The identification with `M` preserves the trace. -/
  tr_iso₁ : ∀ x, tr (iso₁ x) = tr x
  /-- The first inclusion is that of `N` in `M`. -/
  incl_iso₀ : ∀ a : N, incl 0 (iso₀ a) = iso₁ (a : M)
  /-- The Jones projections. -/
  proj : ∀ n, obj (n + 2)
  /-- Each algebra is the basic construction of the two before it. -/
  isBasicConstruction : ∀ n, (sub n).IsBasicConstruction (incl (n + 1)) (proj n)

namespace JonesTower

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

noncomputable instance (n : ℕ) : CStarAlgebra (T.obj n) :=
  T.instCStarAlgebra n

noncomputable instance (n : ℕ) : FiniteVonNeumannAlgebra (T.obj n) :=
  T.instFiniteVonNeumannAlgebra n

instance (n : ℕ) : IIOneFactor (T.obj n) :=
  T.instIIOneFactor n

/-- The inclusion of an algebra of the tower in a later one: the composite of the inclusions
between them. -/
noncomputable def inclLE {m : ℕ} : ∀ {n : ℕ}, m ≤ n → (T.obj m →⋆ₐ[ℂ] T.obj n) :=
  Nat.leRec (StarAlgHom.id ℂ _) fun k _ f => (T.incl k).comp f

@[simp]
theorem inclLE_self (m : ℕ) : T.inclLE le_rfl = StarAlgHom.id ℂ (T.obj m) := by
  simp [inclLE]

theorem inclLE_succ {m n : ℕ} (h : m ≤ n) :
    T.inclLE (h.trans n.le_succ) = (T.incl n).comp (T.inclLE h) := by
  simp only [inclLE]; rw [Nat.leRec_succ (h1 := h)]

theorem tr_inclLE {m n : ℕ} (h : m ≤ n) (x : T.obj m) : tr (T.inclLE h x) = tr x := by
  induction h with
  | refl => simp
  | step h ih => rw [T.inclLE_succ h]; simp [T.tr_incl, ih]

theorem inclLE_trans {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    (T.inclLE h').comp (T.inclLE h) = T.inclLE (h.trans h') := by
  induction h' with
  | refl => rw [T.inclLE_self, StarAlgHom.id_comp]
  | step h' ih => rw [T.inclLE_succ h', T.inclLE_succ (h.trans h'), StarAlgHom.comp_assoc, ih]

/-- The Jones projection `e_{i+1}` in a later algebra of the tower, into which it is carried by the
inclusions.

-/
noncomputable def projIn {i n : ℕ} (h : i + 2 ≤ n) : T.obj n :=
  T.inclLE h (T.proj i)

@[simp]
theorem projIn_self (i : ℕ) : T.projIn (le_refl (i + 2)) = T.proj i := by
  rw [projIn, T.inclLE_self]
  rfl

theorem incl_projIn {i n : ℕ} (h : i + 2 ≤ n) :
    T.incl n (T.projIn h) = T.projIn (h.trans n.le_succ) := by
  rw [projIn, projIn, T.inclLE_succ h]
  rfl

end JonesTower

end Canon.Subfactor
