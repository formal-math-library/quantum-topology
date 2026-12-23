/-
Tests for the principal graph of a planar algebra.
-/
import Canon.PlanarAlgebra.PrincipalGraph
import Canon.PlanarAlgebra.RightTrace.Sanity
import Canon.PrincipalGraph.Pointed.Sanity
import Canon.Lemmas.PlanarAlgebra.JonesRelations
import Canon.Lemmas.PlanarAlgebra.TensorPresentation
import Canon.RepresentationTheory.Modular.GAlgebra

/-!
# Tests for the principal graph of a planar algebra

Minimal idempotents are the primitive ones; in a field the unit is the only one, and in an
algebra of matrices the diagonal matrix units are minimal and every minimal idempotent has a
corner of scalars.  The members of a principal family lie outside the ideals of the Jones
idempotents, and in a planar algebra the family has exactly the unit on the level of closed
networks.  The principal graph is bipartite by the parity of the levels, the distinguished vertex
is its only vertex of level zero, and two principal families of a planar algebra whose levels
are semiprime with corners of scalars give isomorphic principal graphs: the choice of the family
is harmless.

The planar algebra of charges has one principal family and the principal graph with two
vertices joined by one edge.  The planar algebra of tensors on `n` colours has the principal
graph with two vertices joined by `n` edges, for every principal family, and over a field in
which `n` is zero it has no principal family at all.
-/

namespace PlanarAlgebraB

namespace PrincipalGraphSanity

open BasicSanity TraceSanity RightTraceSanity Presentation Presentation.principalGraph

universe u v w

/-! ### Minimal idempotents -/

section MinimalIdempotent

/-- Zero is not a minimal idempotent. -/
theorem not_isMinimalIdempotent_zero {A : Type*} [Ring A] : ¬ IsMinimalIdempotent (0 : A) :=
  fun h => h.2.1 rfl

/-- In a ring without zero divisors, for instance a field, the unit is the only minimal
idempotent. -/
theorem isMinimalIdempotent_iff_eq_one {F : Type*} [Ring F] [IsDomain F] (p : F) :
    IsMinimalIdempotent p ↔ p = 1 := by
  constructor
  · rintro ⟨hp, hp0, -⟩
    exact (IsIdempotentElem.iff_eq_zero_or_one.mp hp).resolve_left hp0
  · rintro rfl
    exact ⟨IsIdempotentElem.one, one_ne_zero,
      fun q hq _ _ => IsIdempotentElem.iff_eq_zero_or_one.mp hq⟩

/-- **Primitive idempotents.** An idempotent is minimal exactly when it is primitive: not zero
and not the sum of two non-zero idempotents whose products vanish. -/
theorem isMinimalIdempotent_iff_isPrimitiveIdempotentElem {A : Type*} [Ring A] (p : A) :
    IsMinimalIdempotent p ↔ IsPrimitiveIdempotentElem p := by
  constructor
  · rintro ⟨hp, hp0, hmin⟩
    refine ⟨hp, hp0, fun f g hf hg hfg hgf hsum => ?_⟩
    have h1 : p * f = f := by rw [← hsum, add_mul, hf.eq, hgf, add_zero]
    have h2 : f * p = f := by rw [← hsum, mul_add, hf.eq, hfg, add_zero]
    rcases hmin f hf h1 h2 with h | h
    · exact Or.inl h
    · exact Or.inr (add_left_cancel ((hsum.trans h.symm).trans (add_zero f).symm))
  · rintro ⟨hp, hp0, hprim⟩
    refine ⟨hp, hp0, fun q hq h1 h2 => ?_⟩
    have hq' : IsIdempotentElem (p - q) := by
      show (p - q) * (p - q) = p - q
      rw [mul_sub, sub_mul, sub_mul, hp.eq, h1, h2, hq.eq, sub_self, sub_zero]
    rcases hprim q (p - q) hq hq' (by rw [mul_sub, h2, hq.eq, sub_self])
      (by rw [sub_mul, h1, hq.eq, sub_self]) (add_sub_cancel q p) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h).symm

/-- A diagonal matrix unit is a minimal idempotent of the algebra of matrices over a field. -/
theorem isMinimalIdempotent_single {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (a : n) : IsMinimalIdempotent (Matrix.single a a (1 : F)) :=
  ⟨(isIdempotentElem_single_and_ne_zero a).1, (isIdempotentElem_single_and_ne_zero a).2,
    fun _ hq h1 h2 => eq_zero_or_eq_single_of_isIdempotentElem a hq h1 h2⟩

/-- The unit matrix of size two is an idempotent that is not minimal: a diagonal matrix unit
lies below it. -/
theorem not_isMinimalIdempotent_one_matrix :
    IsIdempotentElem (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ IsMinimalIdempotent (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨IsIdempotentElem.one, fun h => ?_⟩
  rcases h.2.2 (Matrix.single 0 0 1) (isMinimalIdempotent_single 0).1 (one_mul _) (mul_one _)
    with h0 | h1
  · exact (isMinimalIdempotent_single (F := ℚ) (0 : Fin 2)).2.1 h0
  · have e := congrFun (congrFun h1 1) 1
    rw [Matrix.single_apply_of_ne _ _ _ _ _ (by decide), Matrix.one_apply_eq] at e
    exact zero_ne_one e

/-- A minimal idempotent of an algebra of matrices over a field has a corner of scalars: it is
a matrix of rank one. -/
theorem IsMinimalIdempotent.exists_mul_mul_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {p : Matrix n n F} (hp : IsMinimalIdempotent p) (x : Matrix n n F) :
    ∃ c : F, p * x * p = c • p := by
  obtain ⟨hidem, hp0, hmin⟩ := hp
  obtain ⟨i, j, hij⟩ : ∃ i j, p i j ≠ 0 := by
    by_contra h
    exact hp0 (Matrix.ext fun i j => by_contra fun hij => h ⟨i, j, hij⟩)
  set w : n → F := fun r => p r j with hw
  set φ : n → F := fun s => (p i j)⁻¹ * p i s with hφ
  have hpw : p.mulVec w = w := by
    funext r
    have e := congrFun (congrFun hidem.eq r) j
    rw [Matrix.mul_apply] at e
    exact e
  have hφp : Matrix.vecMul φ p = φ := by
    funext s
    have e := congrFun (congrFun hidem.eq i) s
    rw [Matrix.mul_apply] at e
    show ∑ t, (p i j)⁻¹ * p i t * p t s = (p i j)⁻¹ * p i s
    rw [← e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
  have hφw : φ ⬝ᵥ w = 1 := by
    have e := congrFun (congrFun hidem.eq i) j
    rw [Matrix.mul_apply] at e
    have e' : ∑ t, (p i j)⁻¹ * p i t * p t j = (p i j)⁻¹ * ∑ t, p i t * p t j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
    exact e'.trans (by rw [e, inv_mul_cancel₀ hij])
  have hq : Matrix.vecMulVec w φ = p := by
    rcases hmin (Matrix.vecMulVec w φ)
      (by
        show Matrix.vecMulVec w φ * Matrix.vecMulVec w φ = _
        rw [Matrix.vecMulVec_mul_vecMulVec, hφw, one_smul])
      (by rw [Matrix.mul_vecMulVec, hpw]) (by rw [Matrix.vecMulVec_mul, hφp]) with h | h
    · exfalso
      have e := congrFun (congrFun h i) j
      rw [Matrix.vecMulVec_apply, Matrix.zero_apply] at e
      have e' : p i j * ((p i j)⁻¹ * p i j) = 0 := e
      rw [inv_mul_cancel₀ hij, mul_one] at e'
      exact hij e'
    · exact h
  refine ⟨φ ⬝ᵥ x.mulVec w, ?_⟩
  conv_lhs => rw [← hq]
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec,
    ← hq]
  ext r s
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- In an algebra of dimension one over a field, for instance the level of closed networks of a
planar algebra, the unit is the only minimal idempotent. -/
theorem isMinimalIdempotent_iff_eq_one_of_finrank_eq_one {F : Type*} [Field F] {A : Type*}
    [Ring A] [Algebra F A] (h : Module.finrank F A = 1) (p : A) :
    IsMinimalIdempotent p ↔ p = 1 := by
  have h1 : (1 : A) ≠ 0 := by
    have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by rw [h]; exact Nat.one_pos)
    exact one_ne_zero
  have key : ∀ q : A, IsIdempotentElem q → q = 0 ∨ q = 1 := by
    intro q hq
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : A) h1).mp h q
    have hc : IsIdempotentElem c := by
      have h2 : (c • (1 : A)) * (c • (1 : A)) = c • (1 : A) := hq
      rw [smul_mul_smul_comm, mul_one] at h2
      exact smul_left_injective F h1 h2
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hc with e | e
    · exact Or.inl (by rw [e, zero_smul])
    · exact Or.inr (by rw [e, one_smul])
  constructor
  · rintro ⟨hp, hp0, -⟩
    exact (key p hp).resolve_left hp0
  · rintro rfl
    exact ⟨IsIdempotentElem.one, h1, fun q hq _ _ => key q hq⟩

end MinimalIdempotent

/-! ### Equivalent idempotents -/

section Equivalent

/-- Two idempotents `p` and `p'` of a ring are equivalent when `p = u * v` and `p' = v * u` for
some `u` in `p A p'` and `v` in `p' A p`. -/
def Equivalent {A : Type*} [Ring A] (p p' : A) : Prop :=
  ∃ u v : A, p * u = u ∧ u * p' = u ∧ p' * v = v ∧ v * p = v ∧ u * v = p ∧ v * u = p'

/-- Equivalence of idempotents is symmetric. -/
theorem Equivalent.symm {A : Type*} [Ring A] {p p' : A} (h : Equivalent p p') :
    Equivalent p' p := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨v, u, h3, h4, h1, h2, h6, h5⟩

/-- In a semiprime algebra, two idempotents with corners of scalars, the second not zero, are
equivalent as soon as some product `p * x * p'` is not zero. -/
theorem equivalent_of_mul_mul_ne_zero {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]
    (hsp : ∀ x : A, x ≠ 0 → ∃ a, x * a * x ≠ 0) {p p' : A} (hp : IsIdempotentElem p)
    (hp' : IsIdempotentElem p') (hp'0 : p' ≠ 0) (hsc : ∀ x, ∃ c : F, p * x * p = c • p)
    (hsc' : ∀ x, ∃ c : F, p' * x * p' = c • p') {x : A} (hx : p * x * p' ≠ 0) :
    Equivalent p p' := by
  obtain ⟨a, ha⟩ := hsp _ hx
  obtain ⟨c, hc⟩ := hsc (x * p' * a)
  have huv : p * x * p' * (p' * a * p) = c • p := by
    rw [← hc]
    simp only [mul_assoc]
    rw [← mul_assoc p' p' _, hp'.eq]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at huv
    apply ha
    have e : p * x * p' * a * (p * x * p') = p * x * p' * (p' * a * p) * (x * p') := by
      simp only [mul_assoc]
      rw [← mul_assoc p' p' _, hp'.eq]
    rw [e, huv, zero_mul]
  have h5 : p * x * p' * (c⁻¹ • (p' * a * p)) = p := by
    rw [mul_smul_comm, huv, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have h1 : p * (p * x * p') = p * x * p' := by
    simp only [← mul_assoc]
    rw [hp.eq]
  have h4 : c⁻¹ • (p' * a * p) * p = c⁻¹ • (p' * a * p) := by
    rw [smul_mul_assoc, mul_assoc, hp.eq]
  obtain ⟨d, hd⟩ := hsc' (c⁻¹ • (a * p * x))
  have hvu : c⁻¹ • (p' * a * p) * (p * x * p') = d • p' := by
    rw [← hd, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc p p _, hp.eq]
  have hd1 : d = 1 := by
    have hidem : (d • p') * (d • p') = d • p' := by
      rw [← hvu, mul_assoc, ← mul_assoc (p * x * p') _ _, h5, h1]
    rw [smul_mul_smul_comm, hp'.eq] at hidem
    have hdd : IsIdempotentElem d := smul_left_injective F hp'0 hidem
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hdd with e | e
    · exfalso
      rw [e, zero_smul] at hvu
      apply hx
      have e' : p * x * p' = p * x * p' * (c⁻¹ • (p' * a * p) * (p * x * p')) := by
        rw [(mul_assoc (p * x * p') (c⁻¹ • (p' * a * p)) (p * x * p')).symm, h5, h1]
      rw [e', hvu, mul_zero]
    · exact e
  refine ⟨p * x * p', c⁻¹ • (p' * a * p), h1, ?_, ?_, h4, h5, ?_⟩
  · rw [mul_assoc, hp'.eq]
  · rw [mul_smul_comm]
    simp only [← mul_assoc]
    rw [hp'.eq]
  · rw [hvu, hd1, one_smul]

/-- Equivalent idempotents give corners of the same dimension: for an inclusion of algebras, an
idempotent `p` of the smaller and an idempotent `q` of the larger algebra, the dimension of
`p B q` does not change when `p` and `q` are replaced by equivalent idempotents. -/
theorem Equivalent.finrank_range_eq {F : Type*} [Field F] {A B : Type*} [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] (ι : A →ₐ[F] B) {p p' : A} {q q' : B} (hp : Equivalent p p')
    (hq : Equivalent q q') :
    Module.finrank F (LinearMap.range (LinearMap.mulLeft F (ι p) ∘ₗ LinearMap.mulRight F q)) =
      Module.finrank F
        (LinearMap.range (LinearMap.mulLeft F (ι p') ∘ₗ LinearMap.mulRight F q')) := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := hp
  obtain ⟨s, t, g1, g2, g3, g4, g5, g6⟩ := hq
  have key : ∀ {p p' : A} {q q' : B} {v : A} {s : B}, v * p = v → p' * v = v → q * s = s →
      s * q' = s → ∀ y ∈ LinearMap.range (LinearMap.mulLeft F (ι p) ∘ₗ LinearMap.mulRight F q),
      (LinearMap.mulLeft F (ι v) ∘ₗ LinearMap.mulRight F s) y ∈
        LinearMap.range (LinearMap.mulLeft F (ι p') ∘ₗ LinearMap.mulRight F q') := by
    rintro p p' q q' v s e1 e2 e3 e4 _ ⟨x, rfl⟩
    refine ⟨ι v * x * s, ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    calc ι p' * (ι v * x * s * q') = ι (p' * v) * x * (s * q') := by
          rw [map_mul]
          simp only [mul_assoc]
      _ = ι (v * p) * x * (q * s) := by rw [e1, e2, e3, e4]
      _ = ι v * (ι p * (x * q) * s) := by
          rw [map_mul]
          simp only [mul_assoc]
  have inv : ∀ {p : A} {q : B} {u v : A} {s t : B}, u * v = p → s * t = q → p * p = p →
      q * q = q → ∀ y ∈ LinearMap.range (LinearMap.mulLeft F (ι p) ∘ₗ LinearMap.mulRight F q),
      (LinearMap.mulLeft F (ι u) ∘ₗ LinearMap.mulRight F t)
        ((LinearMap.mulLeft F (ι v) ∘ₗ LinearMap.mulRight F s) y) = y := by
    rintro p q u v s t e1 e2 hpp hqq _ ⟨x, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    calc ι u * (ι v * (ι p * (x * q) * s) * t) = ι (u * v * p) * x * (q * (s * t)) := by
          rw [map_mul, map_mul]
          simp only [mul_assoc]
      _ = ι p * (x * q) := by rw [e1, e2, hpp, hqq, mul_assoc]
  have hpp : p * p = p := by
    calc p * p = p * (u * v) := by rw [h5]
      _ = p * u * v := (mul_assoc _ _ _).symm
      _ = p := by rw [h1, h5]
  have hpp' : p' * p' = p' := by
    calc p' * p' = p' * (v * u) := by rw [h6]
      _ = p' * v * u := (mul_assoc _ _ _).symm
      _ = p' := by rw [h3, h6]
  have hqq : q * q = q := by
    calc q * q = q * (s * t) := by rw [g5]
      _ = q * s * t := (mul_assoc _ _ _).symm
      _ = q := by rw [g1, g5]
  have hqq' : q' * q' = q' := by
    calc q' * q' = q' * (t * s) := by rw [g6]
      _ = q' * t * s := (mul_assoc _ _ _).symm
      _ = q' := by rw [g3, g6]
  exact LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap
    ((LinearMap.mulLeft F (ι v) ∘ₗ LinearMap.mulRight F s).restrict (key h4 h3 g1 g2))
    ((LinearMap.mulLeft F (ι u) ∘ₗ LinearMap.mulRight F t).restrict (key h2 h1 g3 g4))
    (LinearMap.ext fun z => Subtype.ext (inv h6 g6 hpp' hqq' z.1 z.2))
    (LinearMap.ext fun y => Subtype.ext (inv h5 g5 hpp hqq y.1 y.2)))

end Equivalent

/-! ### The Jones idempotents and their ideals -/

section General

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The last Jones idempotent is the Jones projection of the lemma files at the last place. -/
theorem jonesIdempotent_eq_jonesProj (Φ : Presentation K L P incl) (k : ℕ) :
    jonesIdempotent Φ k = Φ.jonesProj (k + 2) (k + 1) :=
  rfl

/-- In a planar algebra the loop parameter is not zero, so its inverse in the Jones
idempotents is a true inverse: the loop parameter times the last Jones idempotent is the diagram
of Temperley and Lieb with a cup above a cap at the last two strings. -/
theorem loopParameter_smul_jonesIdempotent {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (k : ℕ) :
    Φ.loopParameter false ≠ 0 ∧
      Φ.loopParameter false • jonesIdempotent Φ k =
        Φ.toFun (k + 2) (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1))) :=
  ⟨loopParameter_ne_zero hΦ false, by
    rw [jonesIdempotent, smul_smul, mul_inv_cancel₀ (loopParameter_ne_zero hΦ false), one_smul]⟩

/-- In a spherical planar algebra the Jones idempotents are idempotents. -/
theorem IsSpherical.isIdempotentElem_jonesIdempotent {Φ : Presentation K L P incl}
    (hs : Φ.IsSpherical) (hΦ : Φ.IsPlanar) (k : ℕ) : IsIdempotentElem (jonesIdempotent Φ k) :=
  IsSpherical.jonesProj_mul_self hs hΦ (k := k + 2) (j := k) (Nat.le_refl _)

/-- In a spherical planar algebra the Jones idempotent has normalised trace the inverse square
of the loop parameter. -/
theorem IsSpherical.normalizedTrace_jonesIdempotent {Φ : Presentation K L P incl}
    (hs : Φ.IsSpherical) (hΦ : Φ.IsPlanar) (k : ℕ) :
    Φ.normalizedTrace (k + 2) (jonesIdempotent Φ k) = (Φ.loopParameter false)⁻¹ ^ 2 := by
  rw [Presentation.normalizedTrace_eq_trace]
  exact IsSpherical.trace_jonesProj hs hΦ k

/-- In a spherical planar algebra the Jones idempotents are not zero. -/
theorem IsSpherical.jonesIdempotent_ne_zero {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) (k : ℕ) : jonesIdempotent Φ k ≠ 0 := by
  intro h
  have e := IsSpherical.normalizedTrace_jonesIdempotent hs hΦ k
  have e0 : Φ.normalizedTrace (k + 2) 0 = 0 := by
    have e1 := RightTraceSanity.normalizedTrace_smul hΦ (k + 2) 0 (0 : P (k + 2))
    rwa [zero_smul, zero_mul] at e1
  rw [h, e0] at e
  exact pow_ne_zero 2 (inv_ne_zero (loopParameter_ne_zero hΦ false)) e.symm

/-- On the levels of closed networks and of one string the ideal is zero. -/
theorem basicIdeal_zero_one (Φ : Presentation K L P incl) :
    basicIdeal Φ 0 = ⊥ ∧ basicIdeal Φ 1 = ⊥ :=
  ⟨rfl, rfl⟩

/-- The products `x * e * y`, with `x` and `y` in the level below, lie in the ideal. -/
theorem incl_mul_jonesIdempotent_mul_incl_mem (Φ : Presentation K L P incl) (k : ℕ)
    (x y : P (k + 1)) :
    incl (k + 1) x * jonesIdempotent Φ k * incl (k + 1) y ∈ basicIdeal Φ (k + 2) :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- The Jones idempotent lies in its ideal. -/
theorem jonesIdempotent_mem_basicIdeal (Φ : Presentation K L P incl) (k : ℕ) :
    jonesIdempotent Φ k ∈ basicIdeal Φ (k + 2) := by
  have h := incl_mul_jonesIdempotent_mul_incl_mem Φ k 1 1
  rwa [map_one, one_mul, mul_one] at h

/-- The ideal is stable under multiplication on the left by the level below. -/
theorem incl_mul_mem_basicIdeal (Φ : Presentation K L P incl) (k : ℕ) (a : P (k + 1))
    {z : P (k + 2)} (hz : z ∈ basicIdeal Φ (k + 2)) :
    incl (k + 1) a * z ∈ basicIdeal Φ (k + 2) := by
  have hz' : z ∈ Submodule.span K
      {z | ∃ x y : P (k + 1), incl (k + 1) x * jonesIdempotent Φ k * incl (k + 1) y = z} := hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, y, rfl⟩ := hz
    rw [← mul_assoc, ← mul_assoc, ← map_mul]
    exact incl_mul_jonesIdempotent_mul_incl_mem Φ k (a * x) y
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add z z' _ _ hz hz' =>
    rw [mul_add]
    exact Submodule.add_mem _ hz hz'
  | smul c z _ hz =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hz

/-- The ideal is stable under multiplication on the right by the level below. -/
theorem mul_incl_mem_basicIdeal (Φ : Presentation K L P incl) (k : ℕ) (a : P (k + 1))
    {z : P (k + 2)} (hz : z ∈ basicIdeal Φ (k + 2)) :
    z * incl (k + 1) a ∈ basicIdeal Φ (k + 2) := by
  have hz' : z ∈ Submodule.span K
      {z | ∃ x y : P (k + 1), incl (k + 1) x * jonesIdempotent Φ k * incl (k + 1) y = z} := hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, y, rfl⟩ := hz
    rw [mul_assoc, ← map_mul]
    exact incl_mul_jonesIdempotent_mul_incl_mem Φ k x (y * a)
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add z z' _ _ hz hz' =>
    rw [add_mul]
    exact Submodule.add_mem _ hz hz'
  | smul c z _ hz =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hz

/-! ### Principal families -/

/-- A member of a principal family annihilates the ideal of its level. -/
theorem IsPrincipalFamily.mul_eq_zero_of_mem_basicIdeal {Φ : Presentation K L P incl}
    {N : ∀ k, Set (P k)} (hN : IsPrincipalFamily Φ N) :
    ∀ (k : ℕ) {p : P k}, p ∈ N k → ∀ {z : P k}, z ∈ basicIdeal Φ k → p * z = 0
  | 0, p, _, z, hz => by rw [(Submodule.mem_bot K).mp hz, mul_zero]
  | 1, p, _, z, hz => by rw [(Submodule.mem_bot K).mp hz, mul_zero]
  | k + 2, p, hp, z, hz => by
    have hz' : z ∈ Submodule.span K
        {z | ∃ x y : P (k + 1), incl (k + 1) x * jonesIdempotent Φ k * incl (k + 1) y = z} := hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, y, rfl⟩ := hz
      rw [← mul_assoc, ← mul_assoc, hN.2.1 k p hp, zero_mul]
    | zero => rw [mul_zero]
    | add z z' _ _ hz hz' => rw [mul_add, hz, hz', add_zero]
    | smul c z _ hz => rw [mul_smul_comm, hz, smul_zero]

/-- The members of a principal family lie outside the ideals: they stand for the minimal ideals
of the quotient of the level by its ideal. -/
theorem IsPrincipalFamily.notMem_basicIdeal {Φ : Presentation K L P incl} {N : ∀ k, Set (P k)}
    (hN : IsPrincipalFamily Φ N) (k : ℕ) {p : P k} (hp : p ∈ N k) : p ∉ basicIdeal Φ k := by
  intro h
  have e := IsPrincipalFamily.mul_eq_zero_of_mem_basicIdeal hN k hp h
  rw [(hN.1 k p hp).1.eq] at e
  exact (hN.1 k p hp).2.1 e

/-- A level whose ideal is everything has no member of a principal family. -/
theorem IsPrincipalFamily.eq_empty_of_basicIdeal_eq_top {Φ : Presentation K L P incl}
    {N : ∀ k, Set (P k)} (hN : IsPrincipalFamily Φ N) (k : ℕ) (h : basicIdeal Φ k = ⊤) :
    N k = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hp =>
    IsPrincipalFamily.notMem_basicIdeal hN k hp (h ▸ Submodule.mem_top)

/-- A level without members of a principal family has everything in its ideal. -/
theorem IsPrincipalFamily.basicIdeal_eq_top_of_eq_empty {Φ : Presentation K L P incl}
    {N : ∀ k, Set (P k)} (hN : IsPrincipalFamily Φ N) (k : ℕ) (h : N k = ∅) :
    basicIdeal Φ k = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  by_contra hx
  obtain ⟨p, hp, -⟩ := hN.2.2.2.1 k x hx
  rw [h] at hp
  exact hp

/-- Two members of one level of a principal family are equal as soon as some product
`p * x * q` is not zero. -/
theorem IsPrincipalFamily.eq_of_mul_mul_ne_zero {Φ : Presentation K L P incl}
    {N : ∀ k, Set (P k)} (hN : IsPrincipalFamily Φ N) (k : ℕ) {p q : P k} (hp : p ∈ N k)
    (hq : q ∈ N k) {x : P k} (h : p * x * q ≠ 0) : p = q :=
  by_contra fun hpq => h (hN.2.2.1 k p hp q hq hpq x)

/-- **The distinguished vertex.** In a planar algebra the level of closed networks is the field
of scalars, and a principal family has exactly one member there, the unit. -/
theorem IsPrincipalFamily.zero_eq {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    {N : ∀ k, Set (P k)} (hN : IsPrincipalFamily Φ N) : N 0 = {1} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hN.one_mem hΦ, fun p hp => ?_⟩
  exact (isMinimalIdempotent_iff_eq_one_of_finrank_eq_one hΦ.1 p).mp
    (hN.1 0 p hp)

/-- In a planar algebra the unit of the level of closed networks has normalised trace one, so
the condition on the trace says nothing there. -/
theorem normalizedTrace_zero_one_ne_zero {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Φ.normalizedTrace 0 1 ≠ 0 := by
  rw [(RightTraceSanity.normalizedTrace_zero_one hΦ).1]
  exact one_ne_zero

/-- When the loop parameter is zero the normalised trace vanishes on the levels with a string,
so a principal family has no member there; with its third condition on the level of one string
this forces the level of one string to be zero, and no planar algebra is like that. -/
theorem IsPrincipalFamily.eq_empty_of_loopParameter_eq_zero {Φ : Presentation K L P incl}
    {N : ∀ k, Set (P k)} (hN : IsPrincipalFamily Φ N) (h : Φ.loopParameter false = 0) (k : ℕ) :
    N (k + 1) = ∅ :=
  Set.eq_empty_of_forall_notMem fun p hp => hN.2.2.2.2 (k + 1) p hp
    (RightTraceSanity.normalizedTrace_succ_eq_zero_of_loopParameter_eq_zero Φ h k p)

/-! ### The number of edges -/

/-- Between an element of a level and an element of the next level the number of edges is the
dimension of the corner `p P (k + 1) q`. -/
theorem upwardEdges_succ (incl : ∀ k, P k →ₐ[K] P (k + 1)) (k : ℕ) (p : P k) (q : P (k + 1)) :
    upwardEdges incl ⟨k, p⟩ ⟨k + 1, q⟩ = Module.finrank K
      (LinearMap.range (LinearMap.mulLeft K (incl k p) ∘ₗ LinearMap.mulRight K q)) :=
  dif_pos rfl

/-- There are no edges unless the second level is the one after the first: none inside a level,
none downwards, none across two levels. -/
theorem upwardEdges_of_ne (incl : ∀ k, P k →ₐ[K] P (k + 1)) {a b : Σ k, P k}
    (h : b.1 ≠ a.1 + 1) : upwardEdges incl a b = 0 :=
  dif_neg h

/-- The zero element of a level has no edges to the next level. -/
theorem upwardEdges_zero_left (incl : ∀ k, P k →ₐ[K] P (k + 1)) (k : ℕ) (q : P (k + 1)) :
    upwardEdges incl ⟨k, 0⟩ ⟨k + 1, q⟩ = 0 := by
  rw [upwardEdges_succ, map_zero, LinearMap.mulLeft_zero_eq_zero, LinearMap.zero_comp,
    LinearMap.range_zero, finrank_bot]

/-- The zero element of a level has no edges from the level before. -/
theorem upwardEdges_zero_right (incl : ∀ k, P k →ₐ[K] P (k + 1)) (k : ℕ) (p : P k) :
    upwardEdges incl ⟨k, p⟩ ⟨k + 1, 0⟩ = 0 := by
  rw [upwardEdges_succ, LinearMap.mulRight_zero_eq_zero, LinearMap.comp_zero,
    LinearMap.range_zero, finrank_bot]

/-- Between the units of two consecutive levels the number of edges is the dimension of the
upper level. -/
theorem upwardEdges_one_one (incl : ∀ k, P k →ₐ[K] P (k + 1)) (k : ℕ) :
    upwardEdges incl ⟨k, 1⟩ ⟨k + 1, 1⟩ = Module.finrank K (P (k + 1)) := by
  rw [upwardEdges_succ, map_one, LinearMap.mulLeft_one, LinearMap.mulRight_one,
    LinearMap.id_comp, LinearMap.range_id, finrank_top]

/-- The number of edges does not change when the two elements are replaced by equivalent
idempotents. -/
theorem upwardEdges_congr (incl : ∀ k, P k →ₐ[K] P (k + 1)) {k l : ℕ} {p p' : P k}
    {q q' : P l} (hp : Equivalent p p') (hq : Equivalent q q') :
    upwardEdges incl ⟨k, p⟩ ⟨l, q⟩ = upwardEdges incl ⟨k, p'⟩ ⟨l, q'⟩ := by
  by_cases h : l = k + 1
  · subst h
    rw [upwardEdges_succ, upwardEdges_succ]
    exact hp.finrank_range_eq (incl k) hq
  · rw [upwardEdges_of_ne incl h, upwardEdges_of_ne incl h]

end General

/-! ### The principal graph -/

section Graph

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}
  {N : ∀ k, Set (P k)}

/-- A vertex of one level and a vertex of the next level are joined by as many edges as the
dimension of the corner `p P (k + 1) q`. -/
theorem principalGraph_adj_succ (hΦ : Φ.IsPlanar) (hN : IsPrincipalFamily Φ N) (k : ℕ) (p : N k)
    (q : N (k + 1)) :
    (principalGraph hΦ hN).adj ⟨k, p⟩ ⟨k + 1, q⟩ = Module.finrank K (LinearMap.range
      (LinearMap.mulLeft K (incl k p) ∘ₗ LinearMap.mulRight K (q : P (k + 1)))) := by
  show upwardEdges incl ⟨k, p⟩ ⟨k + 1, q⟩ + upwardEdges incl ⟨k + 1, q⟩ ⟨k, p⟩ = _
  rw [upwardEdges_succ, upwardEdges_of_ne incl (a := ⟨k + 1, q⟩) (b := ⟨k, p⟩)
    (by show k ≠ k + 1 + 1; omega), add_zero]

/-- There are no further edges: two vertices whose levels are not consecutive are not joined. -/
theorem principalGraph_adj_eq_zero (hΦ : Φ.IsPlanar) (hN : IsPrincipalFamily Φ N)
    (a b : Σ k, N k) (h1 : b.1 ≠ a.1 + 1) (h2 : a.1 ≠ b.1 + 1) :
    (principalGraph hΦ hN).adj a b = 0 := by
  show upwardEdges incl ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ + upwardEdges incl ⟨b.1, b.2⟩ ⟨a.1, a.2⟩ = 0
  rw [upwardEdges_of_ne incl h1, upwardEdges_of_ne incl h2]

/-- **The principal graph is bipartite**: the levels of two vertices joined by an edge have
different parity. -/
theorem principalGraph_bipartite (hΦ : Φ.IsPlanar) (hN : IsPrincipalFamily Φ N)
    (a b : Σ k, N k) (h : (principalGraph hΦ hN).adj a b ≠ 0) :
    Even a.1 ↔ ¬ Even b.1 := by
  have h' : b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 := by
    by_contra hne
    exact h (principalGraph_adj_eq_zero hΦ hN a b (fun e => hne (Or.inl e))
      fun e => hne (Or.inr e))
  rcases h' with e | e
  · rw [e, Nat.even_add_one]
    exact not_not.symm
  · rw [e]
    exact Nat.even_add_one

/-- The principal graph has no loops. -/
theorem principalGraph_adj_self (hΦ : Φ.IsPlanar) (hN : IsPrincipalFamily Φ N)
    (a : Σ k, N k) : (principalGraph hΦ hN).adj a a = 0 :=
  principalGraph_adj_eq_zero hΦ hN a a (Nat.succ_ne_self _).symm (Nat.succ_ne_self _).symm

/-- The distinguished vertex is the unit of the level of closed networks. -/
theorem principalGraph_base (hΦ : Φ.IsPlanar) (hN : IsPrincipalFamily Φ N) :
    (principalGraph hΦ hN).base = ⟨0, 1, hN.one_mem hΦ⟩ :=
  rfl

/-- The distinguished vertex is the only vertex of the level of closed networks. -/
theorem principalGraph_eq_base_of_fst_eq_zero (hΦ : Φ.IsPlanar) (hN : IsPrincipalFamily Φ N)
    (a : Σ k, N k) (h : a.1 = 0) :
    a = (principalGraph hΦ hN).base := by
  obtain ⟨k, p, hp⟩ := a
  have hk : k = 0 := h
  subst hk
  have hp1 : p = 1 := by
    rw [IsPrincipalFamily.zero_eq hΦ hN] at hp
    exact hp
  subst hp1
  rfl

/-- The distinguished vertex and a vertex `q` of the level of one string are joined by as many
edges as the dimension of the left ideal `P 1 q`. -/
theorem principalGraph_adj_base (hΦ : Φ.IsPlanar) (hN : IsPrincipalFamily Φ N) (q : N 1) :
    (principalGraph hΦ hN).adj (principalGraph hΦ hN).base ⟨1, q⟩ =
      Module.finrank K (LinearMap.range (LinearMap.mulRight K (q : P 1))) := by
  have e' : LinearMap.mulLeft K (incl 0 (1 : P 0)) ∘ₗ LinearMap.mulRight K (q : P 1) =
      LinearMap.mulRight K (q : P 1) := by
    rw [map_one, LinearMap.mulLeft_one, LinearMap.id_comp]
  exact (principalGraph_adj_succ hΦ hN 0 ⟨1, hN.one_mem hΦ⟩ q).trans
    (congrArg (fun f : P 1 →ₗ[K] P 1 => Module.finrank K (LinearMap.range f)) e')

/-- In a level that is semiprime with corners of scalars, every member of a principal family is
equivalent to a member of any other principal family. -/
theorem IsPrincipalFamily.exists_equivalent {N' : ∀ k, Set (P k)}
    (hN : IsPrincipalFamily Φ N) (hN' : IsPrincipalFamily Φ N') (k : ℕ)
    (hsp : ∀ x : P k, x ≠ 0 → ∃ a, x * a * x ≠ 0)
    (hsc : ∀ p : P k, IsMinimalIdempotent p → ∀ x, ∃ c : K, p * x * p = c • p) {p : P k}
    (hp : p ∈ N k) : ∃ p' ∈ N' k, Equivalent p p' := by
  obtain ⟨p', hp', y, hy⟩ :=
    hN'.2.2.2.1 k p (IsPrincipalFamily.notMem_basicIdeal hN k hp)
  have hm := hN.1 k p hp
  have hm' := hN'.1 k p' hp'
  exact ⟨p', hp',
    equivalent_of_mul_mul_ne_zero hsp hm.1 hm'.1 hm'.2.1 (hsc p hm) (hsc p' hm') hy⟩

/-- Two members of one level of a principal family that are equivalent to the same non-zero
idempotent are equal. -/
theorem IsPrincipalFamily.eq_of_equivalent (hN : IsPrincipalFamily Φ N) (k : ℕ)
    {p p' p'' : P k} (hp0 : p ≠ 0)
    (hp' : p' ∈ N k) (hp'' : p'' ∈ N k) (h' : Equivalent p p') (h'' : Equivalent p p'') :
    p' = p'' := by
  by_contra hne
  obtain ⟨u', v', a1, a2, a3, a4, a5, a6⟩ := h'
  obtain ⟨u'', v'', b1, b2, b3, b4, b5, b6⟩ := h''
  have e : v' * u'' = 0 := by
    have e1 := hN.2.2.1 k p' hp' p'' hp'' hne (v' * u'')
    rwa [← mul_assoc, a3, mul_assoc, b2] at e1
  apply hp0
  calc p = u'' * v'' := b5.symm
    _ = p * u'' * v'' := by rw [b1]
    _ = u' * v' * u'' * v'' := by rw [a5]
    _ = u' * (v' * u'') * v'' := by simp only [mul_assoc]
    _ = 0 := by rw [e, mul_zero, zero_mul]

/-- **The choice of the family is harmless.** In a planar algebra whose levels are semiprime
and in which the minimal idempotents have corners of scalars, as in the finite-dimensional
non-degenerate planar algebras over an algebraically closed field of the source, whose levels
are sums of algebras of matrices, two principal families give isomorphic principal graphs. -/
theorem principalGraph_isomorphic (hΦ : Φ.IsPlanar) {N' : ∀ k, Set (P k)}
    (hN : IsPrincipalFamily Φ N) (hN' : IsPrincipalFamily Φ N')
    (hsp : ∀ (k : ℕ) (x : P k), x ≠ 0 → ∃ a, x * a * x ≠ 0)
    (hsc : ∀ (k : ℕ) (p : P k), IsMinimalIdempotent p → ∀ x, ∃ c : K, p * x * p = c • p) :
    (principalGraph hΦ hN).Isomorphic (principalGraph hΦ hN') := by
  have ex : ∀ (k : ℕ) (p : N k), ∃ p' : N' k, Equivalent (p : P k) (p' : P k) := fun k p => by
    obtain ⟨p', hp', h⟩ := IsPrincipalFamily.exists_equivalent hN hN' k (hsp k) (hsc k) p.2
    exact ⟨⟨p', hp'⟩, h⟩
  have ex' : ∀ (k : ℕ) (p' : N' k), ∃ p : N k, Equivalent (p' : P k) (p : P k) := fun k p' => by
    obtain ⟨p, hp, h⟩ := IsPrincipalFamily.exists_equivalent hN' hN k (hsp k) (hsc k) p'.2
    exact ⟨⟨p, hp⟩, h⟩
  choose f hf using ex
  choose g hg using ex'
  have hgf : ∀ k p, g k (f k p) = p := fun k p =>
    Subtype.ext (IsPrincipalFamily.eq_of_equivalent hN k
      (hN'.1 k _ (f k p).2).2.1 (g k (f k p)).2 p.2 (hg k (f k p))
      (hf k p).symm)
  have hfg : ∀ k p', f k (g k p') = p' := fun k p' =>
    Subtype.ext (IsPrincipalFamily.eq_of_equivalent hN' k
      (hN.1 k _ (g k p').2).2.1 (f k (g k p')).2 p'.2 (hf k (g k p'))
      (hg k p').symm)
  refine ⟨Equiv.sigmaCongrRight fun k => ⟨f k, g k, hgf k, hfg k⟩, ?_, ?_⟩
  · show (⟨0, f 0 ⟨1, hN.one_mem hΦ⟩⟩ : Σ k, N' k) = ⟨0, 1, hN'.one_mem hΦ⟩
    have e : f 0 ⟨1, hN.one_mem hΦ⟩ = ⟨1, hN'.one_mem hΦ⟩ :=
      Subtype.ext ((Set.eq_singleton_iff_unique_mem.mp (IsPrincipalFamily.zero_eq hΦ hN')).2 _
        (f 0 ⟨1, hN.one_mem hΦ⟩).2)
    rw [e]
  · rintro ⟨k, p⟩ ⟨l, q⟩
    exact congrArg₂ (· + ·) (upwardEdges_congr incl (hf k p) (hf l q)).symm
      (upwardEdges_congr incl (hf l q) (hf k p)).symm

end Graph

/-! ### Graphs of depth one -/

/-- The pointed graph with two vertices joined by `n` edges, pointed at the first. -/
def multiEdge (n : ℕ) : PointedGraph Bool where
  adj v w := if v = w then 0 else n
  adj_comm v w := by
    by_cases h : v = w
    · rw [h]
    · rw [if_neg h, if_neg (Ne.symm h)]
  base := false

/-- The graph with two vertices joined by one edge is the Dynkin diagram `A₂`. -/
theorem multiEdge_one_isomorphic_dynkinA : (multiEdge 1).Isomorphic (PointedGraph.dynkinA 2 0) :=
  ⟨finTwoEquiv.symm, rfl, by decide⟩

/-- Graphs with two vertices joined by different numbers of edges are not isomorphic. -/
theorem multiEdge_isomorphic_iff (m n : ℕ) : (multiEdge m).Isomorphic (multiEdge n) ↔ m = n := by
  constructor
  · rintro ⟨e, -, he⟩
    have h := he false true
    have hne : e false ≠ e true := fun h' => Bool.false_ne_true (e.injective h')
    have e1 : (multiEdge n).adj (e false) (e true) = n := if_neg hne
    have e2 : (multiEdge m).adj false true = m := rfl
    rw [e1, e2] at h
    exact h.symm
  · rintro rfl
    exact PointedGraph.isomorphic_refl _

section DepthOne

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}
  {N : ∀ k, Set (P k)}

/-- **Depth one.** When a principal family of a planar algebra has one member `q` on the level
of one string and none on the higher levels, the principal graph has two vertices, joined by as
many edges as the dimension of the left ideal `P 1 q`. -/
theorem principalGraph_isomorphic_multiEdge (hΦ : Φ.IsPlanar) (hN : IsPrincipalFamily Φ N)
    {q : P 1} (h1 : N 1 = {q}) (h2 : ∀ k, N (k + 2) = ∅) :
    (principalGraph hΦ hN).Isomorphic
      (multiEdge (Module.finrank K (LinearMap.range (LinearMap.mulRight K q)))) := by
  have hq : q ∈ N 1 := h1 ▸ Set.mem_singleton q
  refine PointedGraph.isomorphic_symm ⟨⟨fun b => if b then ⟨1, q, hq⟩ else ⟨0, 1, hN.one_mem hΦ⟩,
    fun a => decide (a.1 = 1), ?_, ?_⟩, rfl, ?_⟩
  · intro b
    cases b <;> rfl
  · rintro ⟨k, p, hp⟩
    match k, p, hp with
    | 0, p, hp =>
      have hp1 : p = 1 := by
        rw [IsPrincipalFamily.zero_eq hΦ hN] at hp
        exact hp
      subst hp1
      rfl
    | 1, p, hp =>
      have hp1 : p = q := by
        rw [h1] at hp
        exact hp
      subst hp1
      rfl
    | k + 2, p, hp =>
      rw [h2 k] at hp
      exact hp.elim
  · intro v w
    cases v <;> cases w
    · exact principalGraph_adj_self hΦ hN _
    · exact principalGraph_adj_base hΦ hN ⟨q, hq⟩
    · exact ((principalGraph hΦ hN).adj_comm _ _).trans (principalGraph_adj_base hΦ hN ⟨q, hq⟩)
    · exact principalGraph_adj_self hΦ hN _

end DepthOne

/-! ### The planar algebra of charges -/

section Charged

variable {K : Type*} [Field K] (L : ℕ → Type u) (c : Kˣ)

/-- In the planar algebra of charges the Jones idempotents are non-zero scalars. -/
theorem charged_jonesIdempotent_ne_zero (k : ℕ) : jonesIdempotent (charged L c) k ≠ 0 := by
  unfold jonesIdempotent
  refine smul_ne_zero (inv_ne_zero (loopParameter_ne_zero (charged_isPlanar L c) false)) ?_
  exact (chargeFun_of c (k + 2) _).trans_ne (Units.ne_zero _)

/-- In the planar algebra of charges the ideal of every level with at least two strings is the
whole level. -/
theorem charged_basicIdeal (k : ℕ) : basicIdeal (charged L c) (k + 2) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have h := Submodule.smul_mem _ (x * (jonesIdempotent (charged L c) k)⁻¹)
    (jonesIdempotent_mem_basicIdeal (charged L c) k)
  rwa [smul_eq_mul, inv_mul_cancel_right₀ (charged_jonesIdempotent_ne_zero L c k)] at h

/-- **The principal family of the planar algebra of charges**, all of whose levels are the
scalars: the unit on the levels of closed networks and of one string, and nothing above. There
is exactly one principal family. -/
theorem charged_isPrincipalFamily_iff (N : ℕ → Set K) :
    IsPrincipalFamily (charged L c) N ↔ N 0 = {1} ∧ N 1 = {1} ∧ ∀ k, N (k + 2) = ∅ := by
  constructor
  · intro hN
    refine ⟨IsPrincipalFamily.zero_eq (charged_isPlanar L c) hN, ?_, fun k =>
      IsPrincipalFamily.eq_empty_of_basicIdeal_eq_top hN (k + 2) (charged_basicIdeal L c k)⟩
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun p hp =>
      (isMinimalIdempotent_iff_eq_one p).mp (hN.1 1 p hp)⟩
    obtain ⟨p, hp, -⟩ := hN.2.2.2.1 1 1
      (fun h => one_ne_zero ((Submodule.mem_bot K).mp h))
    rwa [(isMinimalIdempotent_iff_eq_one p).mp (hN.1 1 p hp)] at hp
  · rintro ⟨h0, h1, h2⟩
    have hmem : ∀ k, ∀ p ∈ N k, p = 1 := by
      intro k p hp
      match k, hp with
      | 0, hp => rwa [h0] at hp
      | 1, hp => rwa [h1] at hp
      | k + 2, hp =>
        rw [h2 k] at hp
        exact hp.elim
    refine ⟨fun k p hp => (isMinimalIdempotent_iff_eq_one p).mpr (hmem k p hp), fun k p hp => ?_,
      fun k p hp q hq hpq => absurd ((hmem k p hp).trans (hmem k q hq).symm) hpq, ?_, ?_⟩
    · rw [h2 k] at hp
      exact hp.elim
    · intro k x hx
      match k, x, hx with
      | 0, x, hx =>
        refine ⟨1, h0 ▸ Set.mem_singleton _, 1, ?_⟩
        rw [mul_one, mul_one]
        exact fun h => hx ((Submodule.mem_bot K).mpr h)
      | 1, x, hx =>
        refine ⟨1, h1 ▸ Set.mem_singleton _, 1, ?_⟩
        rw [mul_one, mul_one]
        exact fun h => hx ((Submodule.mem_bot K).mpr h)
      | k + 2, x, hx => exact absurd (charged_basicIdeal L c k ▸ Submodule.mem_top) hx
    · intro k p hp
      match k, p, hp with
      | 0, p, hp =>
        rw [hmem 0 p hp, (normalizedTrace_zero_one (charged_isPlanar L c)).1]
        exact one_ne_zero
      | 1, p, hp =>
        rw [hmem 1 p hp, (normalizedTrace_zero_one (charged_isPlanar L c)).2]
        exact one_ne_zero
      | k + 2, p, hp =>
        rw [h2 k] at hp
        exact hp.elim

/-- The planar algebra of charges has a principal family. -/
theorem exists_charged_isPrincipalFamily : ∃ N : ℕ → Set K, IsPrincipalFamily (charged L c) N :=
  ⟨fun k => if k ≤ 1 then {1} else ∅, (charged_isPrincipalFamily_iff L c _).mpr
    ⟨rfl, rfl, fun _ => rfl⟩⟩

/-- **The principal graph of the planar algebra of charges** has two vertices joined by one
edge, the Dynkin diagram `A₂`, whatever the principal family. -/
theorem charged_principalGraph_isomorphic {N : ℕ → Set K}
    (hN : IsPrincipalFamily (charged L c) N) :
    (principalGraph (charged_isPlanar L c) hN).Isomorphic (multiEdge 1) := by
  obtain ⟨-, h1, h2⟩ := (charged_isPrincipalFamily_iff L c N).mp hN
  have h := principalGraph_isomorphic_multiEdge (charged_isPlanar L c) hN h1 h2
  have e : Module.finrank K (LinearMap.range (LinearMap.mulRight K (1 : K))) = 1 := by
    rw [LinearMap.mulRight_one, LinearMap.range_id, finrank_top, Module.finrank_self]
  rwa [e] at h

/-- **The planar algebra of charges has a principal graph**: it has a principal family, with
the unit on the first two levels and no member above, and the principal graph of that family
has two vertices joined by one edge. -/
theorem exists_charged_principalGraph_isomorphic :
    ∃ (N : ℕ → Set K) (hN : IsPrincipalFamily (charged L c) N),
      (principalGraph (charged_isPlanar L c) hN).Isomorphic (multiEdge 1) := by
  obtain ⟨N, hN⟩ := exists_charged_isPrincipalFamily L c
  exact ⟨N, hN, charged_principalGraph_isomorphic L c hN⟩

/-- The principal graph of the planar algebra of charges is not the graph with two vertices
joined by two edges, and it has no third vertex. -/
theorem charged_principalGraph_not_isomorphic {N : ℕ → Set K}
    (hN : IsPrincipalFamily (charged L c) N) :
    ¬ (principalGraph (charged_isPlanar L c) hN).Isomorphic (multiEdge 2) ∧
      ¬ (principalGraph (charged_isPlanar L c) hN).Isomorphic (PointedGraph.dynkinA 3 0) := by
  have h := charged_principalGraph_isomorphic L c hN
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · exact absurd ((multiEdge_isomorphic_iff 1 2).mp
      (PointedGraph.isomorphic_trans (PointedGraph.isomorphic_symm h) h')) (by decide)
  · have h3 := (PointedGraph.isomorphic_trans (PointedGraph.isomorphic_symm h) h').card_eq
    exact absurd h3 (by decide)

end Charged

/-! ### The planar algebra of tensors -/

section Tensor

open WordCalc

variable (K : Type*) [Field K] (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- The planar algebra of tensors of the tests is the presentation by tensors of the lemma
files. -/
theorem tensor_eq_ofTensor : tensor K I = Presentation.ofTensor K I :=
  rfl

/-- **The Jones idempotents of the planar algebra of tensors.** The tangle of Temperley and Lieb
at the last two strings presents the matrix whose entry at two colourings is one when they
agree on the first `k` points and each of them has the same colour on its last two points, and
zero otherwise. -/
theorem tensor_toFun_jonesE_apply (k : ℕ) (γ γ' : Fin k → I) (a a' b b' : I) :
    (tensor K I).toFun (k + 2) (MonoidAlgebra.of K _ (TangleB.jonesE (k + 2) (k + 1)))
        (Fin.snoc (Fin.snoc γ a) a') (Fin.snoc (Fin.snoc γ' b) b') =
      if γ = γ' ∧ a = a' ∧ b = b' then 1 else 0 :=
  Presentation.ofTensor_toFun_jonesE_apply K I k γ γ' a a' b b'

/-- **The basic construction for matrices.** In the planar algebra of tensors the ideal of
every level with at least two strings is the whole level: every matrix unit is a product
`x * e * y` with `x` and `y` matrix units of the level below, up to the number of colours. -/
theorem tensor_basicIdeal (h : (Fintype.card I : K) ≠ 0) (k : ℕ) :
    basicIdeal (tensor K I) (k + 2) = ⊤ := by
  refine eq_top_iff.mpr fun (x : Matrix (Fin (k + 2) → I) (Fin (k + 2) → I) K) _ => ?_
  rw [Matrix.matrix_eq_sum_single x]
  refine Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun β _ => ?_
  have key : Matrix.single α β (1 : K) = (Fintype.card I : K) •
      (inclMat K I (k + 1) (Matrix.single (Fin.init α)
          (Fin.snoc (Fin.init (Fin.init α)) (α (Fin.last (k + 1)))) 1) *
        jonesIdempotent (tensor K I) k *
        inclMat K I (k + 1) (Matrix.single (Fin.snoc (Fin.init (Fin.init α)) (β (Fin.last (k + 1))))
          (Fin.init β) 1)) := by
    unfold jonesIdempotent
    rw [tensor_loopParameter, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ h,
      one_smul]
    exact Presentation.ofTensor_single_eq_incl_mul_jonesE_mul_incl K I k α β
  have e : Matrix.single α β (x α β) = x α β • Matrix.single α β (1 : K) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e, key]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (incl_mul_jonesIdempotent_mul_incl_mem (tensor K I) k _ _))

/-- A principal family of the planar algebra of tensors: the unit on the level of closed
networks, one diagonal matrix unit on the level of one string, and nothing above. -/
def tensorFamily (i : I) : ∀ k : ℕ, Set (Matrix (Fin k → I) (Fin k → I) K)
  | 0 => {1}
  | 1 => {Matrix.single (fun _ => i) (fun _ => i) 1}
  | _ + 2 => ∅

/-- **A principal family of the planar algebra of tensors**, when the number of colours is not
zero in the field: the levels are algebras of matrices, the ideal of the Jones idempotent is
everything from two strings on, and one minimal idempotent of the matrices on the colours
detects every matrix. -/
theorem tensor_isPrincipalFamily (h : (Fintype.card I : K) ≠ 0) (i : I) :
    IsPrincipalFamily (tensor K I) (tensorFamily K I i) := by
  refine ⟨?_, fun k p hp => hp.elim, ?_, ?_, ?_⟩
  · intro k p hp
    match k, p, hp with
    | 0, p, hp =>
      rw [Set.mem_singleton_iff.mp hp]
      exact (isMinimalIdempotent_iff_eq_one_of_finrank_eq_one
        ((tensor_isPlanar_iff K I).mpr h).1 1).mpr rfl
    | 1, p, hp =>
      rw [Set.mem_singleton_iff.mp hp]
      exact isMinimalIdempotent_single _
    | k + 2, p, hp => exact hp.elim
  · intro k p hp q hq hpq
    match k, p, hp, q, hq, hpq with
    | 0, p, hp, q, hq, hpq =>
      exact absurd ((Set.mem_singleton_iff.mp hp).trans (Set.mem_singleton_iff.mp hq).symm) hpq
    | 1, p, hp, q, hq, hpq =>
      exact absurd ((Set.mem_singleton_iff.mp hp).trans (Set.mem_singleton_iff.mp hq).symm) hpq
    | k + 2, p, hp, _, _, _ => exact hp.elim
  · intro k x hx
    match k, x, hx with
    | 0, x, hx =>
      refine ⟨1, rfl, 1, ?_⟩
      rw [mul_one, mul_one]
      exact fun h0 => hx ((Submodule.mem_bot K).mpr h0)
    | 1, x, hx =>
      obtain ⟨r, s, hrs⟩ : ∃ r s, x r s ≠ 0 := by
        by_contra h0
        exact hx ((Submodule.mem_bot K).mpr
          (Matrix.ext fun r s => by_contra fun hrs => h0 ⟨r, s, hrs⟩))
      refine ⟨_, rfl, Matrix.single s (fun _ => i) 1, fun h0 => ?_⟩
      have e := congrFun (congrFun h0 r) fun _ => i
      rw [mul_assoc, Matrix.single_mul_single_same, mul_one, Matrix.mul_single_apply_same,
        mul_one, Matrix.zero_apply] at e
      exact hrs e
    | k + 2, x, hx => exact absurd (tensor_basicIdeal K I h k ▸ Submodule.mem_top) hx
  · intro k p hp
    match k, p, hp with
    | 0, p, hp =>
      rw [Set.mem_singleton_iff.mp hp]
      exact normalizedTrace_zero_one_ne_zero ((tensor_isPlanar_iff K I).mpr h)
    | 1, p, hp =>
      rw [Set.mem_singleton_iff.mp hp, tensor_normalizedTrace_single, pow_one]
      exact inv_ne_zero h
    | k + 2, p, hp => exact hp.elim

/-- **The principal graph of the planar algebra of tensors** on `n` colours has two vertices
joined by `n` edges, whatever the principal family: the matrices on the colours, with one
minimal idempotent `q`, have the left ideal of `q` of dimension `n`. -/
theorem tensor_principalGraph_isomorphic (h : (Fintype.card I : K) ≠ 0)
    {N : ∀ k : ℕ, Set (Matrix (Fin k → I) (Fin k → I) K)}
    (hN : IsPrincipalFamily (tensor K I) N) :
    (principalGraph ((tensor_isPlanar_iff K I).mpr h) hN).Isomorphic
      (multiEdge (Fintype.card I)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 := principalGraph_isomorphic ((tensor_isPlanar_iff K I).mpr h) hN
    (tensor_isPrincipalFamily K I h i) (fun k x hx => exists_mul_mul_ne_zero_matrix x x hx hx)
    (fun k p hp x => IsMinimalIdempotent.exists_mul_mul_eq_smul hp x)
  have h2 := principalGraph_isomorphic_multiEdge ((tensor_isPlanar_iff K I).mpr h)
    (tensor_isPrincipalFamily K I h i) rfl (fun _ => rfl)
  rw [finrank_range_mulRight_single, Fintype.card_fun, Fintype.card_fin, pow_one] at h2
  exact PointedGraph.isomorphic_trans h1 h2

/-- **The planar algebra of tensors has a principal graph** when the number `n` of colours is
not zero in the field: the unit of the closed networks and one diagonal matrix unit on the
colours make a principal family, and the principal graph of that family has two vertices joined
by `n` edges. -/
theorem exists_tensor_principalGraph_isomorphic (h : (Fintype.card I : K) ≠ 0) :
    ∃ (N : ∀ k : ℕ, Set (Matrix (Fin k → I) (Fin k → I) K))
      (hN : IsPrincipalFamily (tensor K I) N),
      (principalGraph ((tensor_isPlanar_iff K I).mpr h) hN).Isomorphic
        (multiEdge (Fintype.card I)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨tensorFamily K I i, tensor_isPrincipalFamily K I h i,
    tensor_principalGraph_isomorphic K I h _⟩

/-- With two colours over the rational numbers the principal graph of the planar algebra of
tensors has a double edge: it is not the Dynkin diagram `A₂`. -/
theorem tensor_rat_principalGraph {N : ∀ k : ℕ, Set (Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℚ)}
    (hN : IsPrincipalFamily (tensor ℚ (Fin 2)) N) :
    (principalGraph (tensor_isPlanar ℚ (Fin 2)) hN).Isomorphic (multiEdge 2) ∧
      ¬ (principalGraph (tensor_isPlanar ℚ (Fin 2)) hN).Isomorphic (multiEdge 1) := by
  have h : (principalGraph (tensor_isPlanar ℚ (Fin 2)) hN).Isomorphic
      (multiEdge (Fintype.card (Fin 2))) :=
    tensor_principalGraph_isomorphic ℚ (Fin 2) (by norm_num) hN
  rw [Fintype.card_fin] at h
  refine ⟨h, fun h' => ?_⟩
  exact absurd ((multiEdge_isomorphic_iff 2 1).mp
    (PointedGraph.isomorphic_trans (PointedGraph.isomorphic_symm h) h')) (by decide)

/-- With two colours over the rational numbers the planar algebra of tensors has a principal
family, and the principal graph of that family has two vertices joined by a double edge. -/
theorem exists_tensor_rat_principalGraph :
    ∃ (N : ∀ k : ℕ, Set (Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℚ))
      (hN : IsPrincipalFamily (tensor ℚ (Fin 2)) N),
      (principalGraph (tensor_isPlanar ℚ (Fin 2)) hN).Isomorphic (multiEdge 2) :=
  ⟨tensorFamily ℚ (Fin 2) 0, tensor_isPrincipalFamily ℚ (Fin 2) (by norm_num) 0,
    (tensor_rat_principalGraph _).1⟩

/-- Every principal family of the planar algebra of tensors has the unit on the level of closed
networks, exactly one member on the level of one string, and no member above. -/
theorem tensor_isPrincipalFamily_subsingleton (h : (Fintype.card I : K) ≠ 0)
    {N : ∀ k : ℕ, Set (Matrix (Fin k → I) (Fin k → I) K)}
    (hN : IsPrincipalFamily (tensor K I) N) :
    N 0 = {1} ∧ (∃ q, N 1 = {q}) ∧ ∀ k, N (k + 2) = ∅ := by
  refine ⟨IsPrincipalFamily.zero_eq ((tensor_isPlanar_iff K I).mpr h) hN, ?_, fun k =>
    IsPrincipalFamily.eq_empty_of_basicIdeal_eq_top hN (k + 2) (tensor_basicIdeal K I h k)⟩
  have h1 : (1 : Matrix (Fin 1 → I) (Fin 1 → I) K) ≠ 0 := by
    intro h0
    have e := congrFun (congrFun h0 fun _ => Classical.arbitrary I) fun _ => Classical.arbitrary I
    rw [Matrix.one_apply_eq, Matrix.zero_apply] at e
    exact one_ne_zero e
  obtain ⟨q, hq, -⟩ := hN.2.2.2.1 1 1 fun h0 => h1 ((Submodule.mem_bot K).mp h0)
  refine ⟨q, Set.eq_singleton_iff_unique_mem.mpr ⟨hq, fun p hp => ?_⟩⟩
  by_contra hpq
  obtain ⟨x, hx⟩ := exists_mul_mul_ne_zero_matrix p q (hN.1 1 p hp).2.1
    (hN.1 1 q hq).2.1
  exact hx (hN.2.2.1 1 p hp q hq hpq x)

/-- **No principal family without a loop parameter.** When the number of colours is zero in the
field, the loop parameter of the presentation by tensors is zero, the normalised trace vanishes
on the level of one string, and no family satisfies the condition on the trace together with
the condition of detection: there is no principal family. -/
theorem not_tensor_isPrincipalFamily (h : (Fintype.card I : K) = 0)
    (N : ∀ k : ℕ, Set (Matrix (Fin k → I) (Fin k → I) K)) :
    ¬ IsPrincipalFamily (tensor K I) N := by
  intro hN
  have h1 := IsPrincipalFamily.basicIdeal_eq_top_of_eq_empty hN 1
    (IsPrincipalFamily.eq_empty_of_loopParameter_eq_zero hN
      ((tensor_loopParameter K I false).trans h) 0)
  have h2 : (1 : Matrix (Fin 1 → I) (Fin 1 → I) K) ∈ basicIdeal (tensor K I) 1 :=
    h1 ▸ Submodule.mem_top
  have h3 := (Submodule.mem_bot K).mp h2
  have e := congrFun (congrFun h3 fun _ => Classical.arbitrary I) fun _ => Classical.arbitrary I
  rw [Matrix.one_apply_eq, Matrix.zero_apply] at e
  exact one_ne_zero e

/-- With two colours over the field with two elements there is no principal family. -/
theorem not_exists_tensor_zmod_two_isPrincipalFamily :
    ¬ ∃ N : ∀ k : ℕ, Set (Matrix (Fin k → Fin 2) (Fin k → Fin 2) (ZMod 2)),
      IsPrincipalFamily (tensor (ZMod 2) (Fin 2)) N := by
  rintro ⟨N, hN⟩
  exact not_tensor_isPrincipalFamily (ZMod 2) (Fin 2) (by rw [Fintype.card_fin]; rfl) N hN

omit [Nonempty I] in
/-- In the planar algebra of tensors the unit of the closed networks and a diagonal matrix unit
on the colours are joined by as many edges as there are colours, and the units of the first two
levels by the square of that number. -/
theorem tensor_upwardEdges (i : I) :
    upwardEdges (inclMat K I) ⟨0, 1⟩ ⟨1, Matrix.single (fun _ => i) (fun _ => i) 1⟩ =
        Fintype.card I ∧
      upwardEdges (inclMat K I) ⟨0, 1⟩ ⟨1, 1⟩ = Fintype.card I ^ 2 := by
  constructor
  · rw [upwardEdges_succ, map_one, LinearMap.mulLeft_one, LinearMap.id_comp,
      finrank_range_mulRight_single, Fintype.card_fun, Fintype.card_fin, pow_one]
  · rw [upwardEdges_one_one, Module.finrank_matrix, Module.finrank_self, mul_one,
      Fintype.card_fun, Fintype.card_fin, pow_one, sq]

omit [Nonempty I] in
/-- **Edges above the first level.** In the planar algebra of tensors a diagonal matrix unit `p`
of any level and a diagonal matrix unit `q` of the next level are joined by as many edges as
there are colours, whether or not the colouring of `q` begins with the colouring of `p`: the
corner `p P q`, with `p` on the left, is spanned by the matrix units from the colourings that
begin with the colouring of `p` to the colouring of `q`. -/
theorem tensor_upwardEdges_single (k : ℕ) (γ : Fin k → I) (β : Fin (k + 1) → I) :
    upwardEdges (inclMat K I) ⟨k, Matrix.single γ γ 1⟩ ⟨k + 1, Matrix.single β β 1⟩ =
      Fintype.card I := by
  rw [upwardEdges_succ]
  let j : (I → K) →ₗ[K] Matrix (Fin (k + 1) → I) (Fin (k + 1) → I) K :=
    ∑ c : I, (LinearMap.proj c : (I → K) →ₗ[K] K).smulRight
      (Matrix.single (Fin.snoc γ c : Fin (k + 1) → I) β (1 : K))
  have hjv : ∀ v : I → K,
      j v = ∑ c : I, Matrix.single (Fin.snoc γ c : Fin (k + 1) → I) β (v c) := by
    intro v
    simp only [j, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Matrix.smul_single, smul_eq_mul, mul_one]
  have hja : ∀ (v : I → K) (c : I), j v (Fin.snoc γ c) β = v c := by
    intro v c
    rw [hjv, Matrix.sum_apply, Finset.sum_eq_single c, Matrix.single_apply_same]
    · intro d _ hd
      exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hd (Fin.snoc_inj.mp h.1).2
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hj : Function.Injective j := by
    intro v w hvw
    funext c
    rw [← hja v c, ← hja w c, hvw]
  have hcomp : ∀ X : Matrix (Fin (k + 1) → I) (Fin (k + 1) → I) K,
      inclMat K I k (Matrix.single γ γ 1) * X * Matrix.single β β 1 =
        j fun c => X (Fin.snoc γ c) β := by
    intro X
    rw [inclMat_single, Finset.sum_mul, Finset.sum_mul, hjv]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  have hr : LinearMap.range (LinearMap.mulLeft K (inclMat K I k (Matrix.single γ γ 1)) ∘ₗ
      LinearMap.mulRight K (Matrix.single β β (1 : K))) = LinearMap.range j := by
    ext M
    constructor
    · rintro ⟨X, rfl⟩
      exact ⟨fun c => X (Fin.snoc γ c) β, ((mul_assoc _ _ _).symm.trans (hcomp X)).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨j v, ((mul_assoc _ _ _).symm.trans (hcomp (j v))).trans ?_⟩
      exact congrArg j (funext fun c => hja v c)
  rw [hr, LinearMap.finrank_range_of_inj hj, Module.finrank_fintype_fun_eq_card]

end Tensor

end PrincipalGraphSanity

end PlanarAlgebraB
