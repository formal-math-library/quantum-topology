import Canon.RepresentationTheory.QuantumGroup.SlTwo.HopfPairing
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace LusztigFormAtBaseChange

open QuantumGroup

variable (k : Type) [Field k]

/-- The Cartan matrix `(2)` of `sl₂`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
abbrev cartanA : Matrix Unit Unit ℤ := .of fun _ _ => 2

/-- `p ↦ p(v²)` is injective from `k[v]` to `k(v)`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem aeval_X_sq_injective :
    Function.Injective (Polynomial.aeval (R := k) (RatFunc.X ^ 2 : RatFunc k)) := by
  intro p r h
  have e : ∀ p : Polynomial k, Polynomial.aeval (RatFunc.X ^ 2 : RatFunc k) p =
      algebraMap (Polynomial k) (RatFunc k) (Polynomial.expand k 2 p) := fun p => by
    rw [← RatFunc.algebraMap_X, ← map_pow, Polynomial.aeval_algebraMap_apply]
    congr 1
  rw [e, e] at h
  exact Polynomial.expand_injective two_pos (RatFunc.algebraMap_injective k h)

/-- The field map `k(v) → k(v)`, `v ↦ v²`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
def sqMap : RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.liftAlgHom (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc k))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_X_sq_injective k))

/-- `sqMap` sends `v` to `v²`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem sqMap_X : sqMap k RatFunc.X = RatFunc.X ^ 2 := by
  have := RatFunc.liftAlgHom_apply_div (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc k))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_X_sq_injective k))
    Polynomial.X 1
  rw [map_one, div_one, map_one, div_one, RatFunc.algebraMap_X, Polynomial.aeval_X] at this
  exact this

/-- `U_v^rat(sl₂)` with symmetriser `d = 2`, made a `k(v)`-algebra through `v ↦ v²`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
def Twisted : Type := Uvrat k cartanA fun _ => 2

/-- The ring structure of `Twisted`, that of `U_v^rat(sl₂)` with `d = 2`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
instance : Ring (Twisted k) := inferInstanceAs (Ring (Uvrat k cartanA fun _ => 2))

/-- The `k(v)`-algebra structure of `Twisted`: `c` acts as `sqMap c`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
instance : Algebra (RatFunc k) (Twisted k) :=
  RingHom.toAlgebra' (S := Twisted k)
    ((algebraMap (RatFunc k) (Uvrat k cartanA fun _ => 2)).comp (sqMap k).toRingHom)
    fun _ x => Algebra.commutes (R := RatFunc k) (A := Uvrat k cartanA fun _ => 2) _ x

/-- Scalars act on `Twisted` through `sqMap`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem twisted_algebraMap (c : RatFunc k) :
    algebraMap (RatFunc k) (Twisted k) c =
      (algebraMap (RatFunc k) (Uvrat k cartanA fun _ => 2) (sqMap k c) : Twisted k) := rfl

/-- The generators of `U_v^rat(sl₂)` with `d = 2`, in `Twisted`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
def twistedGen (g : Gen Unit) : Twisted k := UqAt.gen cartanA (fun _ => 2) (ratParam k) g

/-- `U_v^rat(sl₂)` with `d = 1` to `Twisted`: `E, F, K^{±1}` fixed, `v ↦ v²` on scalars. The
relations `K E = v² E K`, `(v - v⁻¹)[E, F] = K - K⁻¹` go to `K E = v⁴ E K`,
`(v² - v⁻²)[E, F] = K - K⁻¹`.

See more: egno-tensor-categories, p. 102, prose (§5.6, after Definition 5.6.4).
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
def toTwisted : Uvrat k cartanA (fun _ => 1) →ₐ[RatFunc k] Twisted k :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (twistedGen k), by
    rintro _ _ ⟨⟩
    all_goals first
      | (exfalso; exact ‹_ ≠ _› (Subsingleton.elim _ _))
      | skip
    · have h := RingQuot.mkAlgHom_rel (RatFunc k)
        (UqAt.Rel.K_Kinv (A := cartanA) (d := fun _ => 2) (q := ratParam k) ())
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply] at h ⊢
      exact h
    · have h := RingQuot.mkAlgHom_rel (RatFunc k)
        (UqAt.Rel.Kinv_K (A := cartanA) (d := fun _ => 2) (q := ratParam k) ())
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply] at h ⊢
      exact h
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]
    · have h := RingQuot.mkAlgHom_rel (RatFunc k)
        (UqAt.Rel.K_E (A := cartanA) (d := fun _ => 2) (q := ratParam k) () ())
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] at h ⊢
      rw [Algebra.smul_def, twisted_algebraMap]
      rw [Algebra.smul_def] at h
      refine h.trans (congrArg
        (fun c => algebraMap (RatFunc k) (Uvrat k cartanA fun _ => 2) c * _) ?_)
      simp [ratParam, sqMap_X, cartanA]
      try ring
    · have h := RingQuot.mkAlgHom_rel (RatFunc k)
        (UqAt.Rel.K_F (A := cartanA) (d := fun _ => 2) (q := ratParam k) () ())
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] at h ⊢
      rw [Algebra.smul_def, twisted_algebraMap]
      rw [Algebra.smul_def] at h
      refine h.trans (congrArg
        (fun c => algebraMap (RatFunc k) (Uvrat k cartanA fun _ => 2) c * _) ?_)
      simp [ratParam, sqMap_X, cartanA]
      try ring
    · have h := RingQuot.mkAlgHom_rel (RatFunc k)
        (UqAt.Rel.E_F (A := cartanA) (d := fun _ => 2) (q := ratParam k) ())
      simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply] at h ⊢
      rw [Algebra.smul_def, twisted_algebraMap]
      rw [Algebra.smul_def] at h
      refine Eq.trans (congrArg
        (fun c => algebraMap (RatFunc k) (Uvrat k cartanA fun _ => 2) c * _) ?_) h
      simp [ratParam, sqMap_X]⟩

/-- `toTwisted` as a `k`-algebra map `U_v^rat(sl₂) (d = 1) → U_v^rat(sl₂) (d = 2)`.

See more: egno-tensor-categories, p. 102, prose (§5.6, after Definition 5.6.4).
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
def genericMap : Uvrat k cartanA (fun _ => 1) →ₐ[k] Uvrat k cartanA (fun _ => 2) :=
  { ((toTwisted k).toRingHom :
      Uvrat k cartanA (fun _ => 1) →+* Uvrat k cartanA (fun _ => 2)) with
    commutes' := fun c => by
      change toTwisted k (algebraMap k _ c) = _
      rw [IsScalarTower.algebraMap_apply k (RatFunc k) (Uvrat k cartanA fun _ => 1),
        AlgHom.commutes, twisted_algebraMap, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply] }

/-- `genericMap` fixes the generators.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem genericMap_gen (g : Gen Unit) :
    genericMap k (UqAt.gen cartanA (fun _ => 1) (ratParam k) g) =
      UqAt.gen cartanA (fun _ => 2) (ratParam k) g := by
  change toTwisted k (RingQuot.mkAlgHom _ _ (FreeAlgebra.ι _ g)) = _
  simp [toTwisted, twistedGen]
  rfl

/-- `genericMap` acts on scalars by `sqMap`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem genericMap_algebraMap (c : RatFunc k) :
    genericMap k (algebraMap (RatFunc k) _ c) =
      algebraMap (RatFunc k) (Uvrat k cartanA fun _ => 2) (sqMap k c) := by
  change toTwisted k (algebraMap _ _ c) = _
  rw [AlgHom.commutes]
  rfl

/-- `genericMap (c • x) = sqMap c • genericMap x`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem genericMap_smul (c : RatFunc k) (x : Uvrat k cartanA fun _ => 1) :
    genericMap k (c • x) = sqMap k c • genericMap k x := by
  rw [Algebra.smul_def, map_mul, genericMap_algebraMap, ← Algebra.smul_def]

/-- `genericMap` sends the divided powers `E⁽ⁿ⁾ = Eⁿ / [n]_v!` (`d = 1`) to the divided powers
`Eⁿ / [n]_{v²}!` (`d = 2`), and likewise for `F` and the powers of `K^{±1}`.

See more: egno-tensor-categories, p. 102, prose (§5.6, after Definition 5.6.4).
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem genericMap_dividedPower (g : Gen Unit) (n : ℕ) :
    genericMap k (Uvrat.dividedPower k cartanA (fun _ => 1) g n) =
      Uvrat.dividedPower k cartanA (fun _ => 2) g n := by
  have hmap : ∀ (f : RatFunc k →+* RatFunc k) (v : (RatFunc k)ˣ),
      f (balancedFactorial v n) = balancedFactorial (Units.map f.toMonoidHom v) n := by
    intro f v
    simp only [balancedFactorial, balancedInt, map_prod, map_mul, map_sum, map_intCast]
    congr 1
    ext i
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← map_zpow]
    rfl
  have hu : Units.map (sqMap k).toRingHom.toMonoidHom (ratParam k ^ (1 : ℕ)) =
      ratParam k ^ (2 : ℕ) := by
    ext
    simp [ratParam, sqMap_X]
  rcases g with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
  · simp only [Uvrat.dividedPower, genericMap_smul, map_pow, genericMap_gen, map_inv₀]
    congr 2
    exact (hmap (sqMap k).toRingHom _).trans (congrArg (balancedFactorial · n) hu)
  · simp only [Uvrat.dividedPower, genericMap_smul, map_pow, genericMap_gen, map_inv₀]
    congr 2
    exact (hmap (sqMap k).toRingHom _).trans (congrArg (balancedFactorial · n) hu)
  · simp only [Uvrat.dividedPower, map_pow, genericMap_gen]
  · simp only [Uvrat.dividedPower, map_pow, genericMap_gen]

/-- `genericMap` carries the generic Lusztig form with `d = 1` into the one with `d = 2`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem lusztigForm_le_comap_genericMap :
    lusztigForm k cartanA (fun _ => 1) ≤
      (lusztigForm k cartanA fun _ => 2).comap (genericMap k) := by
  refine Algebra.adjoin_le ?_
  rintro x ((rfl | rfl) | ⟨⟨g, n⟩, rfl⟩)
  · show genericMap k (algebraMap (RatFunc k) _ RatFunc.X) ∈ lusztigForm k cartanA fun _ => 2
    rw [genericMap_algebraMap, sqMap_X, map_pow]
    exact pow_mem (show _ ∈ lusztigForm k cartanA (fun _ => 2) from
      Algebra.subset_adjoin (Or.inl (Or.inl rfl))) 2
  · show genericMap k (algebraMap (RatFunc k) _ RatFunc.X⁻¹) ∈ lusztigForm k cartanA fun _ => 2
    rw [genericMap_algebraMap, map_inv₀, sqMap_X, ← inv_pow, map_pow]
    exact pow_mem (show _ ∈ lusztigForm k cartanA (fun _ => 2) from
      Algebra.subset_adjoin (Or.inl (Or.inr rfl))) 2
  · show genericMap k (Uvrat.dividedPower k cartanA (fun _ => 1) g n) ∈
      lusztigForm k cartanA fun _ => 2
    rw [genericMap_dividedPower]
    exact Algebra.subset_adjoin (Or.inr ⟨(g, n), rfl⟩)

/-- `genericMap` restricted to the generic Lusztig forms, `d = 1` to `d = 2`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
def lusztigMap : lusztigForm k cartanA (fun _ => 1) →ₐ[k] lusztigForm k cartanA (fun _ => 2) :=
  ((genericMap k).comp (lusztigForm k cartanA fun _ => 1).val).codRestrict _
    fun x => lusztigForm_le_comap_genericMap k x.2

variable {k}

/-- The relation `v = q` that defines `lusztigFormAt k q`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
abbrev relAt (q : kˣ) (a b : lusztigForm k cartanA fun _ => 2) : Prop :=
  (a : Uvrat k cartanA fun _ => 2) = algebraMap _ _ (RatFunc.X : RatFunc k) ∧
    (b : Uvrat k cartanA fun _ => 2) = algebraMap k _ q

/-- `v` lies in the generic Lusztig form with `d = 2`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem X_mem : algebraMap (RatFunc k) (Uvrat k cartanA fun _ => 2) RatFunc.X ∈
    lusztigForm k cartanA (fun _ => 2) :=
  Algebra.subset_adjoin (Or.inl (Or.inl rfl))

/-- `v⁻¹` lies in the generic Lusztig form with `d = 2`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem Xinv_mem : algebraMap (RatFunc k) (Uvrat k cartanA fun _ => 2) RatFunc.X⁻¹ ∈
    lusztigForm k cartanA (fun _ => 2) :=
  Algebra.subset_adjoin (Or.inl (Or.inr rfl))

/-- `v = q` in `lusztigFormAt k q`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem mk_X (q : kˣ) : RingQuot.mkAlgHom k (relAt q) ⟨_, X_mem⟩ = algebraMap k _ (q : k) := by
  refine Eq.trans (b := RingQuot.mkAlgHom k _
    (algebraMap k (lusztigForm k cartanA fun _ => 2) (q : k))) ?_ (AlgHom.commutes _ _)
  exact RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩

/-- `v⁻¹ = q⁻¹` in `lusztigFormAt k q`.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem mk_Xinv (q : kˣ) :
    RingQuot.mkAlgHom k (relAt q) ⟨_, Xinv_mem⟩ = algebraMap k _ ((q⁻¹ : kˣ) : k) := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hxx : (⟨_, Xinv_mem⟩ : lusztigForm k cartanA fun _ => 2) * ⟨_, X_mem⟩ = 1 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
    rw [← map_mul, inv_mul_cancel₀ hX, map_one]
  have h1 := congrArg (RingQuot.mkAlgHom k (relAt q)) hxx
  rw [map_mul, mk_X, map_one] at h1
  calc _ = RingQuot.mkAlgHom k (relAt q) ⟨_, Xinv_mem⟩ *
        (algebraMap k _ (q : k) * algebraMap k _ ((q⁻¹ : kˣ) : k)) := by
          rw [← map_mul, Units.mul_inv, map_one, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

/-- The `k`-algebra map `U_v^L(sl₂) / (v - q²) → lusztigFormAt k q` (the source in EGNO's
normalisation, `d = 1`): `v ↦ v²`, `K^{±1}` and the divided powers fixed.

See more: egno-tensor-categories, p. 102, prose (§5.6, after Definition 5.6.4).
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
def specializeMap (q : kˣ) :
    specialize k cartanA (fun _ => 1) (lusztigForm k cartanA fun _ => 1) (q ^ 2) →ₐ[k]
      QuantumSl2.DrinfeldJimbo.lusztigFormAt k q :=
  RingQuot.liftAlgHom k ⟨(RingQuot.mkAlgHom k (relAt q)).comp (lusztigMap k),
    fun a b ⟨ha, hb⟩ => by
      have hA : lusztigMap k a = (⟨_, X_mem⟩ : lusztigForm k cartanA fun _ => 2) ^ 2 := by
        apply Subtype.ext
        change genericMap k (a : Uvrat k cartanA fun _ => 1) = _
        rw [ha, genericMap_algebraMap, sqMap_X, map_pow]
        rfl
      have hB : b = algebraMap k _ (((q ^ 2 : kˣ)) : k) := Subtype.ext hb
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hA, hB, AlgHom.commutes, map_pow, mk_X,
        AlgHom.commutes, Units.val_pow_eq_pow_val, map_pow]⟩

/-- `specializeMap` is onto: `lusztigFormAt k q` is generated by `v^{±1} = q^{±1}`, `K^{±1}` and
the divided powers, all of them images.

Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem specializeMap_surjective (q : kˣ) : Function.Surjective (specializeMap q) := by
  intro y
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (relAt q) y
  suffices h : lusztigForm k cartanA (fun _ => 2) ≤
      ((specializeMap q).range.comap (RingQuot.mkAlgHom k (relAt q))).map
        (lusztigForm k cartanA fun _ => 2).val by
    obtain ⟨w, hw, hwz⟩ := h z.2
    have hwz' : w = z := Subtype.ext hwz
    subst hwz'
    exact hw
  refine Algebra.adjoin_le ?_
  rintro x ((rfl | rfl) | ⟨⟨g, n⟩, rfl⟩)
  · refine ⟨⟨_, X_mem⟩, ?_, rfl⟩
    show RingQuot.mkAlgHom k (relAt q) ⟨_, X_mem⟩ ∈ (specializeMap q).range
    rw [mk_X]
    exact Subalgebra.algebraMap_mem _ _
  · refine ⟨⟨_, Xinv_mem⟩, ?_, rfl⟩
    show RingQuot.mkAlgHom k (relAt q) ⟨_, Xinv_mem⟩ ∈ (specializeMap q).range
    rw [mk_Xinv]
    exact Subalgebra.algebraMap_mem _ _
  · refine ⟨⟨_, Algebra.subset_adjoin (Or.inr ⟨(g, n), rfl⟩)⟩, ?_, rfl⟩
    refine ⟨RingQuot.mkAlgHom k _ ⟨Uvrat.dividedPower k cartanA (fun _ => 1) g n,
      Algebra.subset_adjoin (Or.inr ⟨(g, n), rfl⟩)⟩, ?_⟩
    change specializeMap q _ = _
    rw [specializeMap, RingQuot.liftAlgHom_mkAlgHom_apply, AlgHom.comp_apply]
    refine congrArg (RingQuot.mkAlgHom k (relAt q)) ?_
    apply Subtype.ext
    exact genericMap_dividedPower k g n

/-- If `specializeMap q` is injective, `lusztigFormAt k q ≃ₐ[k] U_v^L(sl₂) / (v - q²)` (EGNO's
normalisation, `d = 1`): `lusztigFormAt k q` is EGNO's `U^L` at the parameter `q²`.
See more: egno-tensor-categories, p. 102, prose (§5.6, after Definition 5.6.4).
Catalogue: qt-def-lusztig-integral-form-of-a-quantum-group. -/
theorem nonempty_algEquiv_of_injective (q : kˣ) (h : Function.Injective (specializeMap q)) :
    Nonempty (QuantumSl2.DrinfeldJimbo.lusztigFormAt k q ≃ₐ[k]
      specialize k (.of fun _ _ => 2 : Matrix Unit Unit ℤ) (fun _ => 1)
        (lusztigForm k (.of fun _ _ => 2 : Matrix Unit Unit ℤ) fun _ => 1) (q ^ 2)) :=
  ⟨(AlgEquiv.ofBijective (specializeMap q) ⟨h, specializeMap_surjective q⟩).symm⟩

end LusztigFormAtBaseChange
