import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic

noncomputable section

open scoped Matrix

namespace QuantumGroup

namespace DrinfeldJimbo

namespace ChevalleyLift

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

/-- `K_0 = 1` in the quotient: the relation `Rel.K_zero`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem K_zero_eq_one : (K 0 : DrinfeldJimbo k A P C) = 1 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.K_zero (k := k) (A := A) (P := P) (C := C))
  rw [map_one] at h
  exact h

/-- `K_μ K_ν = K_{μ+ν}` in the quotient: the relation `Rel.K_add`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem K_mul_K (μ ν : ι → ℤ) : (K μ * K ν : DrinfeldJimbo k A P C) = K (μ + ν) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.K_add (k := k) (A := A) (P := P) (C := C) μ ν)
  rw [map_mul] at h
  exact h

/-- `K_{-μ} E_i = v^{-(μ ᵥ* P) i} E_i K_{-μ}` in the quotient: the relation `Rel.K_E` at `-μ`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem K_neg_mul_E (μ : ι → ℤ) (i : ι) : (K (-μ) * E i : DrinfeldJimbo k A P C) =
    (↑(ratParam k ^ (-(μ ᵥ* P) i)) : RatFunc k) • (E i * K (-μ)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.K_E (k := k) (A := A) (P := P) (C := C) (-μ) i)
  simp only [map_mul, map_smul] at h
  rw [Matrix.neg_vecMul, Pi.neg_apply] at h
  exact h

/-- `K_{-μ} F_i = v^{(μ ᵥ* P) i} F_i K_{-μ}` in the quotient: the relation `Rel.K_F` at `-μ`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem K_neg_mul_F (μ : ι → ℤ) (i : ι) : (K (-μ) * F i : DrinfeldJimbo k A P C) =
    (↑(ratParam k ^ (μ ᵥ* P) i) : RatFunc k) • (F i * K (-μ)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.K_F (k := k) (A := A) (P := P) (C := C) (-μ) i)
  simp only [map_mul, map_smul] at h
  rw [Matrix.neg_vecMul, Pi.neg_apply, neg_neg] at h
  exact h

/-- `F_i E_i - E_i F_i = (v_i - v_i⁻¹)⁻¹ (K_{-C i} - K_{C i})` in the quotient: the relation
`Rel.E_F` at `i = i`, both sides negated.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem F_mul_E_sub_E_mul_F (i : ι) : (F i * E i - E i * F i : DrinfeldJimbo k A P C) =
    ((↑(ratParam k ^ (A i i / 2)) : RatFunc k) - ↑(ratParam k ^ (-(A i i / 2))))⁻¹ •
      (K (-C i) - K (C i)) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.E_F (k := k) (A := A) (P := P) (C := C) i i)
  simp only [map_sub, map_mul, map_smul, if_true] at h
  rw [← neg_sub, h, smul_sub, smul_sub, neg_sub]

/-- `F_i E_j - E_j F_i = 0` in the quotient for `i ≠ j`: the relation `Rel.E_F` at `(j, i)`,
negated.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem F_mul_E_sub_of_ne (i j : ι) (h : i ≠ j) :
    (F i * E j - E j * F i : DrinfeldJimbo k A P C) = 0 := by
  have h' := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.E_F (k := k) (A := A) (P := P) (C := C) j i)
  simp only [map_sub, map_mul, map_zero, if_neg (Ne.symm h)] at h'
  rw [← neg_sub, h', neg_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- An algebra map carries a quantum Serre element to the quantum Serre element of the images.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.3, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem map_serre {B B' : Type*} [Ring B] [Algebra (RatFunc k) B] [Ring B']
    [Algebra (RatFunc k) B'] (f : B →ₐ[RatFunc k] B') (X : ι → B) (i j : ι) :
    f (serre k A X i j) = serre k A (fun l => f (X l)) i j := by
  simp only [serre, map_sum, map_smul, map_mul, map_pow]

/-- The quantum Serre relation in the `E_i` holds in the quotient: the relation `Rel.serre_E`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem serre_E_eq_zero (i j : ι) (h : i ≠ j) :
    serre k A (fun l => (E l : DrinfeldJimbo k A P C)) i j = 0 := by
  have h1 := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.serre_E (k := k) (A := A) (P := P) (C := C) i j h)
  rw [map_serre, map_zero] at h1
  exact h1

/-- The quantum Serre relation in the `F_i` holds in the quotient: the relation `Rel.serre_F`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem serre_F_eq_zero (i j : ι) (h : i ≠ j) :
    serre k A (fun l => (F l : DrinfeldJimbo k A P C)) i j = 0 := by
  have h1 := RingQuot.mkAlgHom_rel (RatFunc k)
    (DrinfeldJimbo.Rel.serre_F (k := k) (A := A) (P := P) (C := C) i j h)
  rw [map_serre, map_zero] at h1
  exact h1

/-- Two algebra maps out of `DrinfeldJimbo k A P C` that agree on every `E_i`, `F_i`, `K_μ` are
equal.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.5, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra (RatFunc k) B]
    {f g : DrinfeldJimbo k A P C →ₐ[RatFunc k] B} (hE : ∀ i, f (E i) = g (E i))
    (hF : ∀ i, f (F i) = g (F i)) (hK : ∀ μ, f (K μ) = g (K μ)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  cases x with
  | E i => exact hE i
  | F i => exact hF i
  | K μ => exact hK μ

end ChevalleyLift

open ChevalleyLift

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {A P C : Matrix ι ι ℤ}

variable (k A P C) in
/-- The table of `ω` on the generators: `E_i ↦ F_i`, `F_i ↦ E_i`, `K_μ ↦ K_{-μ}`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
def chevalleyGenerator : Generator ι ι → DrinfeldJimbo k A P C
  | .E i => F i
  | .F i => E i
  | .K μ => K (-μ)

variable (k A P C) in
/-- `ω` as a `k(v)`-algebra endomorphism of `DrinfeldJimbo k A P C`: the lift to the quotient of
the map of free algebras given by `chevalleyGenerator`, which respects every relation of
`DrinfeldJimbo.Rel` (the relation `[E_i, F_i]` goes to itself with both sides negated, by
`K_{C i} ↔ K_{-C i}`; the Serre relations in the `E_i` and in the `F_i` are exchanged).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
def chevalleyAlgHom : DrinfeldJimbo k A P C →ₐ[RatFunc k] DrinfeldJimbo k A P C :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (chevalleyGenerator k A P C), by
    intro x y h
    cases h with
    | K_zero =>
      simp only [map_one, FreeAlgebra.lift_ι_apply, chevalleyGenerator, neg_zero, K_zero_eq_one]
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, chevalleyGenerator]
      rw [K_mul_K, neg_add]
    | K_E μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, chevalleyGenerator]
      exact K_neg_mul_F μ i
    | K_F μ i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, chevalleyGenerator]
      exact K_neg_mul_E μ i
    | E_F i j =>
      by_cases hij : i = j
      · subst hij
        simp only [if_true, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          chevalleyGenerator, neg_neg]
        exact F_mul_E_sub_E_mul_F i
      · simp only [if_neg hij, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply,
          chevalleyGenerator]
        exact F_mul_E_sub_of_ne i j hij
    | serre_E i j h =>
      rw [map_serre, map_zero]
      simp only [FreeAlgebra.lift_ι_apply, chevalleyGenerator]
      exact serre_F_eq_zero i j h
    | serre_F i j h =>
      rw [map_serre, map_zero]
      simp only [FreeAlgebra.lift_ι_apply, chevalleyGenerator]
      exact serre_E_eq_zero i j h⟩

/-- `ω(E_i) = F_i`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalleyAlgHom_E (i : ι) : chevalleyAlgHom k A P C (E i) = F i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `ω(F_i) = E_i`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalleyAlgHom_F (i : ι) : chevalleyAlgHom k A P C (F i) = E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `ω(K_μ) = K_{-μ}`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalleyAlgHom_K (μ : ι → ℤ) : chevalleyAlgHom k A P C (K μ) = K (-μ) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `ω ∘ ω = id`: the lift is its own inverse.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalleyAlgHom_comp_self :
    (chevalleyAlgHom k A P C).comp (chevalleyAlgHom k A P C) = AlgHom.id (RatFunc k) _ := by
  apply algHom_ext
  · intro i
    rw [AlgHom.comp_apply, chevalleyAlgHom_E, chevalleyAlgHom_F, AlgHom.id_apply]
  · intro i
    rw [AlgHom.comp_apply, chevalleyAlgHom_F, chevalleyAlgHom_E, AlgHom.id_apply]
  · intro μ
    rw [AlgHom.comp_apply, chevalleyAlgHom_K, chevalleyAlgHom_K, neg_neg, AlgHom.id_apply]

variable (k A P C) in
/-- The Chevalley involution of `DrinfeldJimbo k A P C`, as a term of `ChevalleyInvolution`: the
automorphism `chevalleyAlgHom`, with itself as inverse.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
def chevalleyInvolutionOf : ChevalleyInvolution k A P C where
  toAlgEquiv := AlgEquiv.ofAlgHom (chevalleyAlgHom k A P C) (chevalleyAlgHom k A P C)
    chevalleyAlgHom_comp_self chevalleyAlgHom_comp_self
  map_E := chevalleyAlgHom_E
  map_F := chevalleyAlgHom_F
  map_K := chevalleyAlgHom_K

/-- Every term of `ChevalleyInvolution k A P C` is `chevalleyInvolutionOf k A P C`: the values on
the generators fix the automorphism, and the other fields are propositions.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem ChevalleyInvolution.eq_chevalleyInvolutionOf (ω : ChevalleyInvolution k A P C) :
    ω = chevalleyInvolutionOf k A P C := by
  have h : ω.toAlgEquiv = (chevalleyInvolutionOf k A P C).toAlgEquiv := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext g
    cases g with
    | E i => exact (ω.map_E i).trans (chevalleyAlgHom_E i).symm
    | F i => exact (ω.map_F i).trans (chevalleyAlgHom_F i).symm
    | K μ => exact (ω.map_K μ).trans (chevalleyAlgHom_K μ).symm
  cases ω
  cases h
  rfl

end DrinfeldJimbo

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)

/-- The Chevalley involution `ω` of the quantum group `U_q(𝔤) = UqRoot k A`, on the source's
datum (torus pairing `P = A`, simple roots `C = 1`): the `k(v)`-algebra automorphism with
`E_i ↦ F_i`, `F_i ↦ E_i`, `K_μ ↦ K_{-μ}` (so `K_{α_i} ↦ K_{α_i}⁻¹`), its own inverse.
`chevalleyInvolution_unique` shows it is the only term of the type, and
`chevalleyInvolution_apply_apply` that `ω² = id`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
def chevalleyInvolution : DrinfeldJimbo.ChevalleyInvolution k A A 1 :=
  DrinfeldJimbo.chevalleyInvolutionOf k A A 1

/-- The Chevalley involution of the simply connected quantum group `UqSimplyConnected k A`
(torus pairing `diag(A i i / 2)`, simple roots `cartanOfGram A`): `E_i ↦ F_i`, `F_i ↦ E_i`,
`K̆_μ ↦ K̆_{-μ}`, its own inverse.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
def chevalleyInvolutionSimplyConnected :
    DrinfeldJimbo.ChevalleyInvolution k A (Matrix.diagonal fun i => A i i / 2) (cartanOfGram A) :=
  DrinfeldJimbo.chevalleyInvolutionOf k A _ _

/-- The inverse of `ω` is `ω`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalleyInvolution_symm :
    (chevalleyInvolution k A).toAlgEquiv.symm = (chevalleyInvolution k A).toAlgEquiv :=
  AlgEquiv.ext fun _ => rfl

/-- `ω² = id`: `ω (ω x) = x` for every `x` of `U_q(𝔤)`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalleyInvolution_apply_apply (x : UqRoot k A) :
    (chevalleyInvolution k A).toAlgEquiv ((chevalleyInvolution k A).toAlgEquiv x) = x :=
  DFunLike.congr_fun
    (DrinfeldJimbo.chevalleyAlgHom_comp_self (k := k) (A := A) (P := A) (C := 1)) x

/-- `ω` is unique: every Chevalley involution of `U_q(𝔤)` is `chevalleyInvolution k A`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.2, unnumbered.
Catalogue: qt-def-chevalley-involution-of-the-quantum-group-e-f-swap. -/
theorem chevalleyInvolution_unique (ω : DrinfeldJimbo.ChevalleyInvolution k A A 1) :
    ω = chevalleyInvolution k A :=
  ω.eq_chevalleyInvolutionOf

end QuantumGroup
