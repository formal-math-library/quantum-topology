import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Abel

/-!
# Algebras embedded in a based quantum torus

Let `f : A →ₐ[R] BasedQuantumTorus u L` be injective and let `x i` be sent to the `i`-th generator.
Then every element of the torus times a monomial with large exponents lies in the image, so a
homomorphism on `A` is determined by its values on the `x i` as soon as these extend to the torus.
If `A` is graded and the `x i` are homogeneous, homogeneous elements go to homogeneous elements,
and generators whose pairing depends only on the degree normalise them.

## Main results

* `Canon.BasedQuantumTorus.exists_forall_monomial_mul_mem_adjoin`;
* `Canon.BasedQuantumTorus.exists_algEquiv_smul_gen`;
* `Canon.BasedQuantumTorus.eq_comp_of_apply_gen`;
* `Canon.BasedQuantumTorus.mem_span_monomial_of_grading`;
* `Canon.BasedQuantumTorus.exists_gen_mul_eq_smul_mul_gen`.
-/

namespace Canon.BasedQuantumTorus

open Matrix Submodule
open scoped AddMonoidAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] {u : Rˣ}
  {L : Matrix ι ι ℤ}

omit [DecidableEq ι] in
theorem monomial_add_eq_smul_mul (a b : ι → ℤ) :
    monomial u L (a + b) =
      ((u ^ (-(a ⬝ᵥ L.mulVec b)) : Rˣ) : R) • (monomial u L a * monomial u L b) := by
  rw [monomial_mul_monomial, smul_smul, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel,
    zpow_zero, Units.val_one, one_smul]

/-- Monomials with non-negative exponents are polynomials in the generators. -/
theorem monomial_mem_adjoin_gen {a : ι → ℤ} (ha : ∀ i, 0 ≤ a i) :
    monomial u L a ∈ Algebra.adjoin R (Set.range (gen u L)) := by
  set P := Algebra.adjoin R (Set.range (gen u L))
  have hadd : ∀ b c, monomial u L b ∈ P → monomial u L c ∈ P → monomial u L (b + c) ∈ P :=
    fun b c hb hc => by
      rw [monomial_add_eq_smul_mul]
      exact P.smul_mem (mul_mem hb hc) _
  have h0 : monomial u L 0 ∈ P := by rw [monomial_zero]; exact one_mem P
  rw [← Finset.univ_sum_single a]
  refine Finset.sum_induction _ (fun b => monomial u L b ∈ P) hadd h0 fun i _ => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (ha i)
  rw [hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Pi.single_add]
    exact hadd _ _ ih (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- Every element times a monomial with large exponents is a polynomial in the generators. -/
theorem exists_forall_monomial_mul_mem_adjoin (y : BasedQuantumTorus u L) :
    ∃ n : ℕ, ∀ a : ι → ℤ, (∀ i, (n : ℤ) ≤ a i) →
      monomial u L a * y ∈ Algebra.adjoin R (Set.range (gen u L)) := by
  have hy := (basis u L).mem_span y
  rw [funext (basis_apply u L)] at hy
  induction hy using span_induction with
  | mem _ h =>
    obtain ⟨b, rfl⟩ := h
    refine ⟨Finset.univ.sup fun i => (b i).natAbs, fun a ha => ?_⟩
    rw [monomial_mul_monomial]
    refine Subalgebra.smul_mem _ (monomial_mem_adjoin_gen fun i => ?_) _
    have := ha i
    have : (b i).natAbs ≤ Finset.univ.sup fun i => (b i).natAbs :=
      Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ i)
    simp only [Pi.add_apply]
    omega
  | zero => exact ⟨0, fun a _ => by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, fun a ha => ?_⟩
    rw [mul_add]
    refine add_mem (hm a fun i => ?_) (hn a fun i => ?_) <;>
      · have := ha i; omega
  | smul c y _ hy =>
    obtain ⟨n, hn⟩ := hy
    exact ⟨n, fun a ha => by rw [mul_smul_comm]; exact Subalgebra.smul_mem _ (hn a ha) c⟩

variable (u L) in
/-- The automorphism of a quantum torus that multiplies each generator by a unit, and so each
monomial by the product of their powers. -/
theorem exists_algEquiv_smul_gen (c : ι → Rˣ) :
    ∃ σ : BasedQuantumTorus u L ≃ₐ[R] BasedQuantumTorus u L,
      (∀ i, σ (gen u L i) = (c i : R) • gen u L i) ∧
      ∀ a, σ (monomial u L a) = ((∏ i, c i ^ a i : Rˣ) : R) • monomial u L a := by
  let f : (ι → Rˣ) → BasedQuantumTorus u L →ₐ[R] BasedQuantumTorus u L := fun d =>
    lift (fun a => ((∏ i, d i ^ a i : Rˣ) : R) • monomial u L a) (by simp [monomial_zero])
      fun a b => by
        simp only [smul_mul_smul_comm, monomial_mul_monomial, smul_smul, Pi.add_apply,
          _root_.zpow_add, Finset.prod_mul_distrib, Units.val_mul]
        congr 1
        ring
  have hinv : ∀ d, (f d).comp (f d⁻¹) = AlgHom.id R _ := fun d => algHom_ext fun a => by
    simp [f, smul_smul, ← Units.val_mul, ← Finset.prod_mul_distrib]
  refine ⟨AlgEquiv.ofAlgHom (f c) (f c⁻¹) (hinv c) (by simpa using hinv c⁻¹), fun i => ?_,
    fun a => lift_monomial _ _ _ a⟩
  simp [f, gen, Pi.single_apply, apply_ite, Finset.prod_ite_eq']

variable {A : Type*} [Semiring A] [Algebra R A] {f : A →ₐ[R] BasedQuantumTorus u L} {x : ι → A}

/-- For every element of the torus, a monomial and its product with it are images. -/
theorem exists_apply_eq_monomial_mul (hfx : ∀ i, f (x i) = gen u L i)
    (y : BasedQuantumTorus u L) :
    ∃ (a : ι → ℤ) (m z : A), m ∈ Algebra.adjoin R (Set.range x) ∧
      z ∈ Algebra.adjoin R (Set.range x) ∧ f m = monomial u L a ∧ f z = monomial u L a * y := by
  have h : (Algebra.adjoin R (Set.range x)).map f = Algebra.adjoin R (Set.range (gen u L)) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    exact congrArg (fun g => Algebra.adjoin R (Set.range g)) (funext hfx)
  obtain ⟨n, hn⟩ := exists_forall_monomial_mul_mem_adjoin y
  have hm := monomial_mem_adjoin_gen (u := u) (L := L) (a := fun _ => (n : ℤ))
    fun _ => Int.natCast_nonneg n
  have hz := hn (fun _ => (n : ℤ)) fun _ => le_rfl
  rw [← h, Subalgebra.mem_map] at hm hz
  obtain ⟨m, hm, hm'⟩ := hm
  obtain ⟨z, hz, hz'⟩ := hz
  exact ⟨_, m, z, hm, hz, hm', hz'⟩

/-- Two ring homomorphisms out of `A`, one of which extends to the torus, agree if they agree on
the scalars and on the preimages of the generators. -/
theorem ringHom_eq_comp_of_apply_gen {B : Type*} [Semiring B] (hf : Function.Injective f)
    (hfx : ∀ i, f (x i) = gen u L i) (ψ : A →+* B) (g : BasedQuantumTorus u L →+* B)
    (hr : ∀ r, ψ (algebraMap R A r) = g (algebraMap R _ r))
    (h : ∀ i, ψ (x i) = g (gen u L i)) : ψ = g.comp f.toRingHom := by
  have hle : ∀ y ∈ Algebra.adjoin R (Set.range x), ψ y = g (f y) := fun y hy => by
    induction hy using Algebra.adjoin_induction with
    | mem _ hy =>
      obtain ⟨i, rfl⟩ := hy
      exact (h i).trans (congrArg g (hfx i)).symm
    | algebraMap r => rw [f.commutes, hr]
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | mul a b _ _ ha hb => simp only [map_mul, ha, hb]
  refine RingHom.ext fun w => ?_
  obtain ⟨a, m, z, hm, hz, hma, hza⟩ := exists_apply_eq_monomial_mul hfx (f w)
  have hmw : m * w = z := hf (by rw [map_mul, hma, hza])
  refine ((isUnit_monomial u L a).map g).mul_left_cancel ?_
  calc g (monomial u L a) * ψ w = ψ m * ψ w := by rw [hle m hm, hma]
    _ = g (f z) := by rw [← map_mul, hmw, hle z hz]
    _ = g (monomial u L a) * g.comp f.toRingHom w := by rw [hza, map_mul]; rfl

/-- Two homomorphisms out of `A`, one of which extends to the torus, agree if they agree on the
preimages of the generators. -/
theorem eq_comp_of_apply_gen {B : Type*} [Semiring B] [Algebra R B] (hf : Function.Injective f)
    (hfx : ∀ i, f (x i) = gen u L i) (ψ : A →ₐ[R] B) (g : BasedQuantumTorus u L →ₐ[R] B)
    (h : ∀ i, ψ (x i) = g (gen u L i)) : ψ = g.comp f :=
  AlgHom.coe_ringHom_injective (ringHom_eq_comp_of_apply_gen hf hfx ψ.toRingHom g.toRingHom
    (fun r => (ψ.commutes r).trans (g.commutes r).symm) h)

section Grading

variable {G : Type*} [AddCommGroup G] (D : (ι → ℤ) →+ G)

variable (u L) in
/-- The coaction that puts each monomial in the degree of its exponent. -/
noncomputable def gradingHom :
    BasedQuantumTorus u L →ₐ[R] (BasedQuantumTorus u L)[G] :=
  lift (fun a => AddMonoidAlgebra.single (D a) (monomial u L a))
    (by rw [map_zero, monomial_zero]; rfl)
    (fun a b => by
      rw [AddMonoidAlgebra.single_mul_single, monomial_mul_monomial, map_add,
        AddMonoidAlgebra.smul_single])

omit [DecidableEq ι] in
theorem gradingHom_apply_mem_span (y : BasedQuantumTorus u L) (e : G) :
    (gradingHom u L D y).coeff e ∈ span R (monomial u L '' {a | D a = e}) := by
  classical
  have hy := (basis u L).mem_span y
  rw [funext (basis_apply u L)] at hy
  induction hy using span_induction with
  | mem _ h =>
    obtain ⟨a, rfl⟩ := h
    rw [gradingHom, lift_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    exacts [subset_span ⟨a, h, rfl⟩, zero_mem _]
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem hy hz
  | smul c y _ hy =>
    rw [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    exact Submodule.smul_mem _ c hy

/-- A homogeneous element of a graded algebra goes to a combination of monomials of its degree. -/
theorem mem_span_monomial_of_grading (hf : Function.Injective f)
    (hfx : ∀ i, f (x i) = gen u L i) {δ : A →ₐ[R] A[G]}
    (hδx : ∀ i, δ (x i) = AddMonoidAlgebra.single (D (Pi.single i 1)) (x i))
    {z : A} {e : G} (hz : δ z = AddMonoidAlgebra.single e z) :
    f z ∈ span R (monomial u L '' {a | D a = e}) := by
  have h := DFunLike.congr_fun (eq_comp_of_apply_gen hf hfx
    ((AddMonoidAlgebra.mapAlgHom G f).comp δ) (gradingHom u L D) fun i => by
      simp [hδx, hfx, gradingHom, gen]) z
  have hval := gradingHom_apply_mem_span (u := u) (L := L) D (f z) e
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hz, AddMonoidAlgebra.mapAlgHom_single] at h
  rwa [← h, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hval

/-- A generator whose pairing with the exponents depends only on their degree quasi-commutes with
every combination of monomials of one degree. -/
theorem exists_gen_mul_eq_smul_mul_gen (i : ι)
    (hD : ∀ a, D a = 0 → (L *ᵥ a) i = (a ᵥ* L) i) (e : G) :
    ∃ n : ℤ, ∀ y ∈ span R (monomial u L '' {a | D a = e}),
      gen u L i * y = ((u ^ n : Rˣ) : R) • (y * gen u L i) := by
  by_cases he : ∃ a, D a = e
  · obtain ⟨a₀, ha₀⟩ := he
    refine ⟨(L *ᵥ a₀) i - (a₀ ᵥ* L) i, fun y hy => ?_⟩
    induction hy using span_induction with
    | mem _ h =>
      obtain ⟨a, ha, rfl⟩ := h
      have h0 := hD (a - a₀) (by rw [map_sub, ha, ha₀, sub_self])
      rw [mulVec_sub, sub_vecMul, Pi.sub_apply, Pi.sub_apply] at h0
      rw [gen, monomial_mul_monomial_comm, single_dotProduct, one_mul, dotProduct_mulVec,
        dotProduct_single, mul_one]
      congr 3
      linarith
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, add_mul, smul_add, hy, hz]
    | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc, hy, smul_comm]
  · refine ⟨0, fun y hy => ?_⟩
    have hempty : {a | D a = e} = (∅ : Set (ι → ℤ)) := by
      ext a; simpa using fun h => he ⟨a, h⟩
    rw [hempty, Set.image_empty, span_empty, Submodule.mem_bot] at hy
    simp [hy]

end Grading

end Canon.BasedQuantumTorus
