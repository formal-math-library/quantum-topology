import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.RingTheory.Idempotents

noncomputable section

open FreeAlgebra CategoryTheory QuiverHecke
universe v

namespace DegenerateAffineHecke

/-- Generators `X_a`, `T_i` of `H̄_n`. See more: Webster, *Knot invariants*, Def. 9.1.
See more: Rouquier, *2-Kac–Moody algebras*, §3.1.2, unnumbered.
Catalogue: qt-def-degenerate-affine-hecke-algebra. -/
inductive Gen (n : ℕ) | /-- `X_a`. -/ x (a : Fin n) | /-- `T_i = s_i`. -/ t (i : Fin (n - 1))

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The relations of `H̄_n`: `T_i² = 1`, the braid relations, commuting `X`'s and
`T_i X_a - X_{s_i a} T_i = -δ_{a,i} + δ_{a,i+1}`. See more: Webster, *Knot invariants*, Def. 9.1.
See more: Rouquier, *2-Kac–Moody algebras*, §3.1.2, unnumbered.
Catalogue: qt-def-degenerate-affine-hecke-algebra. -/
inductive Rel : FreeAlgebra k (Gen n) → FreeAlgebra k (Gen n) → Prop
  | /-- `T_i² = 1`. -/ sq (i) : Rel (ι k (.t i) * ι k (.t i)) 1
  | /-- Distant `T`'s commute. -/ far (i j : Fin (n - 1)) (h : i.1 + 1 < j.1) :
      Rel (ι k (.t i) * ι k (.t j)) (ι k (.t j) * ι k (.t i))
  | /-- `T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}`. -/ braid (i j : Fin (n - 1)) (h : j.1 = i.1 + 1) :
      Rel (ι k (.t i) * ι k (.t j) * ι k (.t i)) (ι k (.t j) * ι k (.t i) * ι k (.t j))
  | /-- `X`'s commute. -/ comm (a b : Fin n) :
      Rel (ι k (.x a) * ι k (.x b)) (ι k (.x b) * ι k (.x a))
  | /-- `T_i X_a - X_{s_i a} T_i = -δ_{a,i} + δ_{a,i+1}`. -/ mixed (i : Fin (n - 1)) (a : Fin n) :
      Rel (ι k (.t i) * ι k (.x a) - ι k (.x (sw i a)) * ι k (.t i))
        (if a = lft i then -1 else if a = rgt i then 1 else 0)

end DegenerateAffineHecke

/-- The degenerate affine Hecke algebra `H̄_n` of `GL_n` over `k` (`H̄_0 = k`, `H̄_1 = k[X_1]`).
See more: Webster, *Knot invariants*, Def. 9.1. See more: Rouquier, *2-Kac–Moody algebras*, §3.1.2,
unnumbered. Catalogue: qt-def-degenerate-affine-hecke-algebra. -/
abbrev DegenerateAffineHecke (k : Type*) [CommRing k] (n : ℕ) : Type _ :=
  RingQuot (DegenerateAffineHecke.Rel (k := k) (n := n))

namespace DegenerateAffineHecke

variable (k : Type*) [CommRing k] {n : ℕ}

/-- `X_a ∈ H̄_n`. See more: Webster, *Knot invariants*, Def. 9.1. See more: Rouquier, *2-Kac–Moody
algebras*, §3.1.2, unnumbered. Catalogue: qt-def-degenerate-affine-hecke-algebra. -/
def X (a : Fin n) : DegenerateAffineHecke k n := RingQuot.mkAlgHom k Rel (ι k (.x a))

/-- `T_i ∈ H̄_n`. See more: Webster, *Knot invariants*, Def. 9.1. See more: Rouquier, *2-Kac–Moody
algebras*, §3.1.2, unnumbered. Catalogue: qt-def-degenerate-affine-hecke-algebra. -/
def T (i : Fin (n - 1)) : DegenerateAffineHecke k n := RingQuot.mkAlgHom k Rel (ι k (.t i))

/-- `∏_{i ∈ I} (X - i)^{d(i)}`, with `I = supp d` and `d(i) > 0` on `I`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose. See more: Webster, *Knot invariants*,
Def. 9.4. Catalogue: qt-def-degenerate-cyclotomic-hecke-algebra. -/
def cyclotomicPoly (d : k →₀ ℕ) : Polynomial k := d.prod fun i m => (Polynomial.X - .C i) ^ m

/-- `H̄_n(I, d) = H̄_n / (∏_{i ∈ I} (X_1 - i)^{d(i)})` (`H̄_0(I, d) = k`; `d = 0`, `n ≥ 1` gives 0).
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose. See more: Webster, *Knot invariants*,
Def. 9.4. Catalogue: qt-def-degenerate-cyclotomic-hecke-algebra. -/
abbrev Cyclotomic (n : ℕ) (d : k →₀ ℕ) : Type _ :=
  RingQuot fun a b : DegenerateAffineHecke k n =>
    (∃ a₀ : Fin n, a₀.1 = 0 ∧ a = Polynomial.aeval (X k a₀) (cyclotomicPoly k d)) ∧ b = 0

/-- `k[X_1, …, X_n] ⊆ H̄_n`. See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose.
Catalogue: qt-def-generalized-weight-space-m-a-of-a-degenerate-affine-hecke-al. -/
def polynomials (n : ℕ) : Subalgebra k (DegenerateAffineHecke k n) :=
  Algebra.adjoin k (Set.range (X k))

variable {k} (M : Type*) [AddCommGroup M] [Module (DegenerateAffineHecke k n) M]

/-- `M_a`: the `k[X]`-submodule of `m` supported at `a ∈ k^n` (each `X_j - a_j` nilpotent on `m`).
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose.
Catalogue: qt-def-generalized-weight-space-m-a-of-a-degenerate-affine-hecke-al. -/
def weightSpace (a : Fin n → k) : Submodule (polynomials k n) M where
  carrier := {m | ∀ j, ∃ N : ℕ, (X k j - algebraMap k _ (a j)) ^ N • m = 0}
  zero_mem' j := ⟨0, smul_zero _⟩
  add_mem' {m m'} hm hm' j := by
    obtain ⟨N, hN⟩ := hm j; obtain ⟨N', hN'⟩ := hm' j
    exact ⟨N' + N, by rw [smul_add, pow_add, mul_smul, hN, smul_zero, zero_add, ← pow_add, add_comm,
      pow_add, mul_smul, hN', smul_zero]⟩
  smul_mem' c m hm j := by
    obtain ⟨N, hN⟩ := hm j
    have hc : Commute (X k j - algebraMap k _ (a j)) (c : DegenerateAffineHecke k n) :=
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute c.2 fun _ ⟨b, hb⟩ => hb ▸ by
        have h : Commute (X k j) (X k b) := by
          show X k j * X k b = _
          simpa only [X, ← map_mul] using RingQuot.mkAlgHom_rel k (Rel.comm j b)
        exact h.sub_left (Algebra.commutes _ _)
    exact ⟨N, by rw [Subalgebra.smul_def, ← mul_smul, (hc.pow_left N).eq, mul_smul, hN, smul_zero]⟩

variable (n) in
/-- `M ∈ C̄_Γ` (`Γ = I_1`): `M = ⊕_{a ∈ Γ^n} M_a` (the `M_a` are independent and span `M`).
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose.
Catalogue: qt-def-the-category-c-of-integral-weight-degenerate-affine-hecke-al. -/
def IsIntegralWeight (I : Set k) : Prop :=
  iSupIndep (fun a : Fin n → I => weightSpace M fun j => (a j : k)) ∧
    ⨆ a : Fin n → I, weightSpace M (fun j => (a j : k)) = ⊤

variable (k n) in
/-- `C̄_Γ`, `Γ = I_1` (full subcategory of `kH̄_n`-modules).
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose.
Catalogue: qt-def-the-category-c-of-integral-weight-degenerate-affine-hecke-al. -/
abbrev IntegralWeightMod (I : Set k) : Type _ :=
  ObjectProperty.FullSubcategory fun M : ModuleCat.{v} (DegenerateAffineHecke k n) =>
    IsIntegralWeight n M I

variable (F : Type*) [Field F] (I : Set F)

/-- `S_ν`: `X_i - X_j` (`ν_i ≠ ν_j`), `X_i - X_j + 1` (`ν_i + 1 ≠ ν_j`), `i ≠ j`, as in
`QuiverHecke.localizedRing`. See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose.
Catalogue: qt-def-the-algebra-h-n. -/
def locSet (ν : Fin n → I) : Set (MvPolynomial (Fin n) F) := {f | ∃ i j, i ≠ j ∧
  ((ν i ≠ ν j ∧ f = .X i - .X j) ∨ ((ν i : F) + 1 ≠ ν j ∧ f = .X i - .X j + 1))}

/-- Generators of `Ō'H̄_n`: those of `H̄_n`, `1_ν`, and `(f 1_ν)⁻¹` for `f ∈ S_ν`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose. Catalogue: qt-def-the-algebra-h-n. -/
inductive LocGen (n : ℕ)
  | /-- `X_a`, `T_i`. -/ base (g : Gen n) | /-- `1_ν`. -/ idem (ν : Fin n → I)
  | /-- `(f 1_ν)⁻¹`. -/ inv (ν : Fin n → I) (f : locSet F I ν)

open scoped Classical in
/-- Relations of `Ō'H̄_n`: those of `H̄_n`, orthogonal idempotents `1_ν` commuting with `X`,
`(f 1_ν)⁻¹` inverse to `f(X) 1_ν` in `1_ν(-)1_ν`, and
`T_i 1_ν - 1_{s_i ν} T_i = (X_{i+1} - X_i)⁻¹ (1_ν - 1_{s_i ν})`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose. Catalogue: qt-def-the-algebra-h-n. -/
inductive LocRel : FreeAlgebra F (LocGen F I n) → FreeAlgebra F (LocGen F I n) → Prop
  | /-- `H̄_n`. -/ base {a b} (h : Rel a b) :
      LocRel (lift F (ι F ∘ .base) a) (lift F (ι F ∘ .base) b)
  | /-- `1_ν 1_ν' = δ 1_ν`. -/ idem (ν ν') :
      LocRel (ι F (.idem ν) * ι F (.idem ν')) (if ν = ν' then ι F (.idem ν) else 0)
  | /-- `1_ν X_a = X_a 1_ν`. -/ idem_x (ν a) :
      LocRel (ι F (.idem ν) * ι F (.base (.x a))) (ι F (.base (.x a)) * ι F (.idem ν))
  | /-- `u = 1_ν u 1_ν`. -/ inv (ν f) :
      LocRel (ι F (.inv ν f)) (ι F (.idem ν) * ι F (.inv ν f) * ι F (.idem ν))
  | /-- `u f 1_ν = 1_ν`. -/ inv_l (ν f) : LocRel
      (ι F (.inv ν f) * evalMul f.1 (fun a => ι F (.base (.x a))) (ι F (.idem ν))) (ι F (.idem ν))
  | /-- `f 1_ν u = 1_ν`. -/ inv_r (ν f) : LocRel
      (evalMul f.1 (fun a => ι F (.base (.x a))) (ι F (.idem ν)) * ι F (.inv ν f)) (ι F (.idem ν))
  | /-- The intertwiner relation. -/ inter (i : Fin (n - 1)) (ν : Fin n → I) : LocRel
      (ι F (.base (.t i)) * ι F (.idem ν) - ι F (.idem (ν ∘ sw i)) * ι F (.base (.t i)))
      (if h : ν (lft i) = ν (rgt i) then 0 else
        ι F (.inv ν ⟨.X (rgt i) - .X (lft i), rgt i, lft i, Fin.ne_of_val_ne (Nat.succ_ne_self _),
          .inl ⟨Ne.symm h, rfl⟩⟩) -
        ι F (.inv (ν ∘ sw i) ⟨.X (rgt i) - .X (lft i), rgt i, lft i,
          Fin.ne_of_val_ne (Nat.succ_ne_self _), .inl ⟨by
            simp only [Function.comp_apply, sw, Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact h, rfl⟩⟩))

/-- The unital algebra presented by `LocRel`. See more: Rouquier, *2-Kac–Moody algebras*, p. 30,
prose. Catalogue: qt-def-the-algebra-h-n. -/
abbrev LocHull (n : ℕ) : Type _ := RingQuot (LocRel F I (n := n))

/-- `Ō'H̄_n = Ō' ⊗_{k[X]} H̄_n` (non-unitary): the span of the `1_ν h` in `LocHull`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose. Catalogue: qt-def-the-algebra-h-n. -/
def localized (n : ℕ) : NonUnitalSubalgebra F (LocHull F I n) := NonUnitalAlgebra.adjoin F
  (⋃ ν, Set.range fun h : LocHull F I n => RingQuot.mkAlgHom F _ (ι F (LocGen.idem ν)) * h)

namespace LocHull

variable {n : ℕ}

/-- `1_ν ∈ LocHull`. See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose.
Catalogue: qt-def-the-algebra-h-n. -/
def idem (ν : Fin n → I) : LocHull F I n := RingQuot.mkAlgHom F _ (ι F (.idem ν))

/-- `X_a ∈ LocHull`. See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose.
Catalogue: qt-def-the-algebra-h-n. -/
def X (a : Fin n) : LocHull F I n := RingQuot.mkAlgHom F _ (ι F (.base (.x a)))

/-- `T_i ∈ LocHull`. See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose.
Catalogue: qt-def-the-algebra-h-n. -/
def T (i : Fin (n - 1)) : LocHull F I n := RingQuot.mkAlgHom F _ (ι F (.base (.t i)))

/-- `H̄_n → LocHull`, `X_a ↦ X_a`, `T_i ↦ T_i`. See more: Rouquier, *2-Kac–Moody algebras*, p. 30,
prose. Catalogue: qt-def-the-algebra-h-n. -/
def ofHecke : DegenerateAffineHecke F n →ₐ[F] LocHull F I n :=
  RingQuot.liftAlgHom F ⟨(RingQuot.mkAlgHom F _).comp (lift F (ι F ∘ LocGen.base)),
    fun _ _ h => RingQuot.mkAlgHom_rel F (LocRel.base h)⟩

open scoped IsMulCommutative in
/-- `f ↦ f(X)`, `F[X_1, …, X_n] → LocHull` (through the commutative subalgebra `F[X]`).
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose. Catalogue: qt-def-the-algebra-h-n. -/
def poly : MvPolynomial (Fin n) F →ₐ[F] LocHull F I n :=
  haveI : IsMulCommutative (Algebra.adjoin F (Set.range (X F I (n := n)))) :=
    Algebra.isMulCommutative_adjoin F <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      have h := RingQuot.mkAlgHom_rel F (LocRel.base (F := F) (I := I) (Rel.comm (k := F) a b))
      simp only [map_mul, lift_ι_apply, Function.comp_apply] at h
      exact h
  (Algebra.adjoin F (Set.range (X F I))).val.comp
    (MvPolynomial.aeval fun a => ⟨X F I a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)

/-- `f ↦ 1_ν f(X) 1_ν = f(X) 1_ν`, `F[X_1, …, X_n] → 1_ν LocHull 1_ν`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose. Catalogue: qt-def-the-algebra-h-n. -/
def cornerPoly (ν : Fin n → I) :
    MvPolynomial (Fin n) F →+* IsIdempotentElem.Corner (show IsIdempotentElem (idem F I ν) from
      (map_mul (RingQuot.mkAlgHom F (LocRel F I)) (ι F (LocGen.idem ν))
        (ι F (LocGen.idem ν))).symm.trans
        ((RingQuot.mkAlgHom_rel F (LocRel.idem ν ν)).trans
          (congrArg (RingQuot.mkAlgHom F (LocRel F I)) (if_pos rfl)))) :=
  have he : idem F I ν * idem F I ν = idem F I ν := by
    have h := RingQuot.mkAlgHom_rel F (LocRel.idem (F := F) (I := I) (n := n) ν ν)
    rwa [if_pos rfl, map_mul] at h
  have hc (f : MvPolynomial (Fin n) F) : Commute (idem F I ν) (poly F I f) := by
    have hf : poly F I f ∈ Algebra.adjoin F (Set.range (X F I)) := SetLike.coe_mem _
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hf ?_
    rintro _ ⟨a, rfl⟩
    have h := RingQuot.mkAlgHom_rel F (LocRel.idem_x (F := F) (I := I) ν a)
    rwa [map_mul, map_mul] at h
  { toFun f := ⟨idem F I ν * poly F I f * idem F I ν, _, rfl⟩
    map_one' := Subtype.ext <| by
      show idem F I ν * poly F I 1 * idem F I ν = idem F I ν
      rw [map_one, mul_one, he]
    map_mul' f g := Subtype.ext <| by
      show idem F I ν * poly F I (f * g) * idem F I ν =
        idem F I ν * poly F I f * idem F I ν * (idem F I ν * poly F I g * idem F I ν)
      have key : idem F I ν * (poly F I g * idem F I ν) = poly F I g * idem F I ν := by
        rw [← mul_assoc, (hc g).eq, mul_assoc, he]
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (idem F I ν) (idem F I ν), he, key]
    map_zero' := Subtype.ext <| by
      show idem F I ν * poly F I 0 * idem F I ν = 0
      rw [map_zero, mul_zero, zero_mul]
    map_add' f g := Subtype.ext <| by
      show idem F I ν * poly F I (f + g) * idem F I ν =
        idem F I ν * poly F I f * idem F I ν + idem F I ν * poly F I g * idem F I ν
      rw [map_add, mul_add, add_mul] }

open scoped IsMulCommutative in
/-- `F[X][S_ν⁻¹] → 1_ν LocHull 1_ν`, `f / g ↦ (g 1_ν)⁻¹ f 1_ν` (`(g 1_ν)⁻¹` built from the
generators `(f 1_ν)⁻¹`, `f ∈ S_ν`): the action of the `ν`-component of `Ō'`
(`QuiverHecke.localizedRing`) on `Ō'H̄_n`. See more: Rouquier, *2-Kac–Moody algebras*, p. 30, prose.
Catalogue: qt-def-the-algebra-h-n. -/
def cornerHom (ν : Fin n → I) : Localization (Submonoid.closure (locSet F I ν)) →+*
    IsIdempotentElem.Corner (show IsIdempotentElem (idem F I ν) from
      (map_mul (RingQuot.mkAlgHom F (LocRel F I)) (ι F (LocGen.idem ν))
        (ι F (LocGen.idem ν))).symm.trans
        ((RingQuot.mkAlgHom_rel F (LocRel.idem ν ν)).trans
          (congrArg (RingQuot.mkAlgHom F (LocRel F I)) (if_pos rfl)))) :=
  have he : idem F I ν * idem F I ν = idem F I ν := by
    have h := RingQuot.mkAlgHom_rel F (LocRel.idem (F := F) (I := I) (n := n) ν ν)
    rwa [if_pos rfl, map_mul] at h
  have hS : ∀ f : MvPolynomial (Fin n) F, poly F I f = evalMul f (X F I) 1 := fun f => by
    have : IsMulCommutative (Algebra.adjoin F (Set.range (X F I (n := n)))) :=
      Algebra.isMulCommutative_adjoin F <| by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        have h := RingQuot.mkAlgHom_rel F (LocRel.base (F := F) (I := I) (Rel.comm (k := F) a b))
        simp only [map_mul, lift_ι_apply, Function.comp_apply] at h
        exact h
    let y : Fin n → Algebra.adjoin F (Set.range (X F I (n := n))) := fun a =>
      ⟨X F I a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
    have h1 : evalMul f y 1 = MvPolynomial.aeval y f := by
      simp only [evalMul, mul_one, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_eq', List.prod_ofFn, Algebra.smul_def]
    have h2 := congrArg (Algebra.adjoin F (Set.range (X F I (n := n)))).val h1
    simp only [evalMul, map_sum, map_smul, map_mul, map_list_prod, List.map_ofFn, map_pow,
      map_one, Function.comp_def] at h2
    exact h2.symm
  have hmk : ∀ f : MvPolynomial (Fin n) F, RingQuot.mkAlgHom F (LocRel F I)
      (evalMul f (fun a => ι F (LocGen.base (.x a))) (ι F (.idem ν))) =
        poly F I f * idem F I ν := fun f => by
    simp only [hS, evalMul, map_sum, map_smul, map_mul, map_list_prod, List.map_ofFn, map_pow,
      Function.comp_def, Finset.sum_mul, smul_mul_assoc, mul_one, X, idem]
  have hunit (f) (hf : f ∈ locSet F I ν) : IsUnit (cornerPoly F I ν f) := by
    have hu := RingQuot.mkAlgHom_rel F (LocRel.inv (F := F) (I := I) ν ⟨f, hf⟩)
    have hl := RingQuot.mkAlgHom_rel F (LocRel.inv_l (F := F) (I := I) ν ⟨f, hf⟩)
    have hr := RingQuot.mkAlgHom_rel F (LocRel.inv_r (F := F) (I := I) ν ⟨f, hf⟩)
    rw [map_mul, map_mul] at hu
    rw [map_mul, hmk] at hl hr
    set u := RingQuot.mkAlgHom F (LocRel F I) (ι F (LocGen.inv ν ⟨f, hf⟩))
    change u = idem F I ν * u * idem F I ν at hu
    change u * (poly F I f * idem F I ν) = idem F I ν at hl
    change poly F I f * idem F I ν * u = idem F I ν at hr
    have heu : idem F I ν * u = u :=
      calc idem F I ν * u = idem F I ν * (idem F I ν * u * idem F I ν) := by rw [← hu]
        _ = idem F I ν * u * idem F I ν := by rw [← mul_assoc, ← mul_assoc, he]
        _ = u := hu.symm
    have hue : u * idem F I ν = u :=
      calc u * idem F I ν = idem F I ν * u * idem F I ν * idem F I ν := by rw [← hu]
        _ = idem F I ν * u * idem F I ν := by rw [mul_assoc _ (idem F I ν), he]
        _ = u := hu.symm
    refine ⟨⟨cornerPoly F I ν f, ⟨u, u, hu.symm⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · show idem F I ν * poly F I f * idem F I ν * u = idem F I ν
      rw [mul_assoc (poly F I f), heu] at hr
      rw [mul_assoc _ (idem F I ν) u, heu, mul_assoc, hr, he]
    · show u * (idem F I ν * poly F I f * idem F I ν) = idem F I ν
      rw [← mul_assoc, ← mul_assoc, hue, mul_assoc, hl]
  OreLocalization.universalHom (cornerPoly F I ν)
    (IsUnit.liftRight ((cornerPoly F I ν : MvPolynomial (Fin n) F →* _).comp
      (Submonoid.closure (locSet F I ν)).subtype) fun s => by
        obtain ⟨s, hs⟩ := s
        show IsUnit (cornerPoly F I ν s)
        induction hs using Submonoid.closure_induction with
        | mem f hf => exact hunit f hf
        | one => rw [map_one (cornerPoly F I ν)]; exact isUnit_one
        | mul x y _ _ hx hy => rw [map_mul (cornerPoly F I ν)]; exact hx.mul hy)
    fun _ => rfl

end LocHull

variable {V : Type*} [Category V] [Preadditive V] {E : V ⥤ V} (Xe : E ⟶ E)

/-- `X_1 = E X ∈ End(E²)`. See more: Rouquier, *2-Kac–Moody algebras*, p. 58, prose.
Catalogue: qt-con-conversion-of-the-endomorphism-t-between-affine-degenerate-a. -/
def endX₁ : End (E ⋙ E) := Functor.whiskerRight Xe E

/-- `X_2 = X E ∈ End(E²)`. See more: Rouquier, *2-Kac–Moody algebras*, p. 58, prose.
Catalogue: qt-con-conversion-of-the-endomorphism-t-between-affine-degenerate-a. -/
def endX₂ : End (E ⋙ E) := Functor.whiskerLeft E Xe

/-- Degenerate/nil conversion `T ↦ (EX - XE + 1) T + 1`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 58, prose.
Catalogue: qt-con-conversion-of-the-endomorphism-t-between-affine-degenerate-a. -/
def degenerateConversion (Te : End (E ⋙ E)) : End (E ⋙ E) := (endX₁ Xe - endX₂ Xe + 1) * Te + 1

/-- Affine/nil conversion `T ↦ (q EX - XE) T + q`. See more: Rouquier, *2-Kac–Moody algebras*,
p. 58, prose. Catalogue: qt-con-conversion-of-the-endomorphism-t-between-affine-degenerate-a. -/
def affineConversion [Linear k V] (q : k) (Te : End (E ⋙ E)) : End (E ⋙ E) :=
  (q • endX₁ Xe - endX₂ Xe) * Te + algebraMap k _ q

end DegenerateAffineHecke

/-- The `m`-th power `E^m` of an endofunctor (`E^0 = 𝟭`, `E^{m+1} = E E^m`, i.e. `E^m ⋙ E`).
See more: Rouquier, *2-Kac–Moody algebras*, p. 60, prose.
Catalogue: qt-con-the-morphism-0h-r-1-end-e-s-e-t-r-1. -/
def CategoryTheory.Functor.iterate {V : Type*} [Category V] (E : V ⥤ V) : ℕ → V ⥤ V
  | 0 => 𝟭 V
  | m + 1 => E.iterate m ⋙ E

namespace DegenerateAffineHecke

variable {k : Type*} [CommRing k] {V : Type*} [Category V] [Preadditive V]

/-- `ψ(h) = ε^l ∘ F_t τ_{st} E_t^r ∘ F_t E_s h ∘ F_t τ_{ts} E_t^r ∘ η` on `E_s E_t^r 1_λ`
(`1_λ = ι`, `h` acting on `E_t^{r+1}` through `ρ`). See more: Rouquier, *2-Kac–Moody algebras*,
p. 60, prose. Catalogue: qt-con-the-morphism-0h-r-1-end-e-s-e-t-r-1. -/
def psi {Λ : Type*} [Category Λ] (ι : Λ ⥤ V) (Es Et Ft : V ⥤ V) (η : 𝟭 V ⟶ Et ⋙ Ft)
    (ε : Et ⋙ Ft ⟶ 𝟭 V) (τts : Es ⋙ Et ⟶ Et ⋙ Es) (τst : Et ⋙ Es ⟶ Es ⋙ Et) (r : ℕ)
    (ρ : NilAffineHecke k (r + 1) →+* End (Et.iterate (r + 1))) (h : NilAffineHecke k (r + 1)) :
    End (ι ⋙ Et.iterate r ⋙ Es) :=
  Functor.whiskerLeft (ι ⋙ Et.iterate r ⋙ Es) η ≫
    Functor.whiskerLeft (ι ⋙ Et.iterate r) (Functor.whiskerRight τts Ft) ≫
    Functor.whiskerRight (Functor.whiskerLeft ι (ρ h)) (Es ⋙ Ft) ≫
    Functor.whiskerLeft (ι ⋙ Et.iterate r) (Functor.whiskerRight τst Ft) ≫
    Functor.whiskerLeft (ι ⋙ Et.iterate r ⋙ Es) ε

end DegenerateAffineHecke
