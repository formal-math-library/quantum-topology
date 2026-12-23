import Canon.Published3.TambaraYamagami.KleinDatum
import Canon.Lemmas.FSymbol.FPdim
import Canon.Lemmas.TambaraYamagami.Model

/-!
# Tests of the diagonal Tambara–Yamagami datum of the Klein four-group

* Values: the generators `(1, 0)` and `(0, 1)` pair to `-1` with themselves and to `1` with each
  other, so that `(1, 1)` pairs to `1` with itself; these values and the scalar determine the
  datum.
* Classification: the bicharacter of a datum of the Klein four-group is isomorphic to the diagonal
  one exactly when some element does not pair to `1` with itself. By the Tambara–Yamagami theorem
  this says which Tambara–Yamagami categories of the Klein four-group are tensor equivalent to the
  diagonal one.
* Non-example: the hyperbolic bicharacter `(-1) ^ (x₁ y₂ + x₂ y₁)` with the scalar `1 / 2` is a
  datum too, and its category is not tensor equivalent to the diagonal one.
* The category: its simple object `m` has Frobenius–Perron dimension `2`, the whole category has
  dimension `8`, and the zigzag of `m` is `1 / 2`.
-/

namespace Published3.TambaraYamagami

universe v

open CategoryTheory MonoidalCategory
open _root_.TambaraYamagami (Datum TY formBicharacter signChar signChar_one signChar_eq_one_iff)

section Values

variable (k : Type v) [Field k] [NeZero (2 : k)]

/-- Value. The generators `(1, 0)` and `(0, 1)` pair to `-1` with themselves. -/
theorem kleinDatum_chi_self :
    (kleinDatum k).χ (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0)) = -1 ∧
      (kleinDatum k).χ (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (0, 1)) = -1 :=
  ⟨signChar_one, signChar_one⟩

/-- Value. The generators `(1, 0)` and `(0, 1)` pair to `1` with each other. -/
theorem kleinDatum_chi_fst_snd :
    (kleinDatum k).χ (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = 1 :=
  (signChar_eq_one_iff two_ne_zero _).2 (by decide)

/-- Value. The element `(1, 1)` pairs to `1` with itself. -/
theorem kleinDatum_chi_one_one :
    (kleinDatum k).χ (Multiplicative.ofAdd (1, 1)) (Multiplicative.ofAdd (1, 1)) = 1 :=
  (signChar_eq_one_iff two_ne_zero _).2 (by decide)

end Values

section Classification

variable {k : Type v} [Field k]

/-- The values of the bicharacter of a datum of the Klein four-group are signs. -/
theorem chi_eq_one_or_eq_neg_one (d : Datum k (Multiplicative (ZMod 2 × ZMod 2)))
    (a b : Multiplicative (ZMod 2 × ZMod 2)) : d.χ a b = 1 ∨ d.χ a b = -1 := by
  have h2 : ∀ a : Multiplicative (ZMod 2 × ZMod 2), a * a = 1 := by decide
  have h : d.χ a b * d.χ a b = 1 := by
    rw [← MonoidHom.mul_apply, ← map_mul, h2, map_one, MonoidHom.one_apply]
  have h' : ((d.χ a b : kˣ) : k) * ((d.χ a b : kˣ) : k) = 1 := by
    rw [← Units.val_mul, h, Units.val_one]
  exact (mul_self_eq_one_iff.1 h').imp (fun h => Units.ext h) (fun h => Units.ext h)

/-- The homomorphism of the Klein four-group into itself with given values `a` and `b` at the two
generators. -/
def ofGenerators (a b : Multiplicative (ZMod 2 × ZMod 2)) :
    Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2) :=
  AddMonoidHom.toMultiplicative
    ((LinearMap.toSpanSingleton (ZMod 2) (ZMod 2 × ZMod 2) a.toAdd).coprod
      (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2 × ZMod 2) b.toAdd)).toAddMonoidHom

/-- The bicharacter of a datum of the Klein four-group in a basis `a`, `b` with `χ(a, a) = -1`,
`χ(b, b) = -1` and `χ(a, b) = 1`. -/
theorem chi_ofGenerators [NeZero (2 : k)] (d : Datum k (Multiplicative (ZMod 2 × ZMod 2)))
    {a b : Multiplicative (ZMod 2 × ZMod 2)} (haa : d.χ a a = -1) (hbb : d.χ b b = -1)
    (hab : d.χ a b = 1) (x y : Multiplicative (ZMod 2 × ZMod 2)) :
    d.χ (ofGenerators a b x) (ofGenerators a b y) = (kleinDatum k).χ x y := by
  have hba : d.χ b a = 1 := (d.symm b a).trans hab
  have hx : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd (1, 0) ∨
      x = Multiplicative.ofAdd (0, 1) ∨
        x = Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1) := by
    decide
  have h1 : ofGenerators a b (Multiplicative.ofAdd (1, 0)) = a := by
    simp [ofGenerators]
  have h2 : ofGenerators a b (Multiplicative.ofAdd (0, 1)) = b := by
    simp [ofGenerators]
  obtain ⟨k1, k2⟩ := kleinDatum_chi_self k
  have k3 := kleinDatum_chi_fst_snd k
  have k4 := ((kleinDatum k).symm _ _).trans k3
  rcases hx x with rfl | rfl | rfl | rfl <;> rcases hx y with rfl | rfl | rfl | rfl <;>
    simp only [map_one, map_mul, MonoidHom.one_apply, MonoidHom.mul_apply, h1, h2, haa, hbb, hab,
      hba, k1, k2, k3, k4]

variable [NeZero (2 : k)]

/-- Property. The datum is determined by the values of the bicharacter on the two generators and by
the scalar. -/
theorem eq_kleinDatum (d : Datum k (Multiplicative (ZMod 2 × ZMod 2)))
    (h1 : d.χ (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0)) = -1)
    (h2 : d.χ (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (0, 1)) = -1)
    (h3 : d.χ (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = 1)
    (hτ : d.τ = 1 / 2) : d = kleinDatum k := by
  have hid : ∀ x, ofGenerators (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) x = x := by
    decide
  have hχ : d.χ = (kleinDatum k).χ := MonoidHom.ext fun x => MonoidHom.ext fun y => by
    rw [← chi_ofGenerators d h1 h2 h3, hid, hid]
  rcases d with ⟨χ, _, _, τ, _⟩
  cases hχ
  cases hτ
  rfl

/-- Property. The bicharacter of a datum of the Klein four-group is isomorphic to the diagonal one
exactly when some element does not pair to `1` with itself. -/
theorem exists_mulEquiv_kleinDatum_iff (d : Datum k (Multiplicative (ZMod 2 × ZMod 2))) :
    (∃ f : Multiplicative (ZMod 2 × ZMod 2) ≃* Multiplicative (ZMod 2 × ZMod 2),
      ∀ x y, d.χ (f x) (f y) = (kleinDatum k).χ x y) ↔ ∃ a, d.χ a a ≠ 1 := by
  have hne : (-1 : kˣ) ≠ 1 := fun h => by
    have h1 := (signChar_eq_one_iff (k := k) two_ne_zero 1).1 (signChar_one.trans h)
    exact absurd h1 (by decide)
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f (Multiplicative.ofAdd (1, 0)), ?_⟩
    rw [hf, (kleinDatum_chi_self k).1]
    exact hne
  · rintro ⟨a, ha⟩
    have haa := (chi_eq_one_or_eq_neg_one d a a).resolve_left ha
    have h2 : ∀ a : Multiplicative (ZMod 2 × ZMod 2), a * a = 1 := by decide
    have ha1 : a ≠ 1 := fun h => ha (by rw [h, map_one])
    obtain ⟨b, hb1, hab⟩ : ∃ b, b ≠ 1 ∧ d.χ a b = 1 := by
      have hex : ∀ a : Multiplicative (ZMod 2 × ZMod 2), ∃ c, c ≠ 1 ∧ c ≠ a := by decide
      obtain ⟨c, hc1, hca⟩ := hex a
      rcases chi_eq_one_or_eq_neg_one d a c with h | h
      · exact ⟨c, hc1, h⟩
      · refine ⟨a * c, fun h' => hca ?_, by rw [map_mul, haa, h, neg_mul_neg, one_mul]⟩
        rw [← one_mul c, ← h2 a, mul_assoc, h', mul_one]
    have hgen : ∀ a b x : Multiplicative (ZMod 2 × ZMod 2),
        a = 1 ∨ b = 1 ∨ a = b ∨ x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
      decide
    have hne' : a ≠ b := fun h => ha (by nth_rewrite 2 [h]; exact hab)
    have hbb : d.χ b b = -1 := by
      refine (chi_eq_one_or_eq_neg_one d b b).resolve_left fun h => hb1 (d.nondegenerate b fun x => ?_)
      have hba : d.χ b a = 1 := (d.symm b a).trans hab
      rcases (((hgen a b x).resolve_left ha1).resolve_left hb1).resolve_left hne' with
        rfl | rfl | rfl | rfl
      · exact map_one _
      · exact hba
      · exact h
      · rw [map_mul, hba, h, one_mul]
    have hinj : Function.Injective (ofGenerators a b) := by
      rw [injective_iff_map_eq_one]
      intro x hx
      refine (kleinDatum k).nondegenerate x fun y => ?_
      rw [← chi_ofGenerators d haa hbb hab, hx, map_one, MonoidHom.one_apply]
    exact ⟨MulEquiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj),
      chi_ofGenerators d haa hbb hab⟩

/-- Property. A Tambara–Yamagami category of the Klein four-group is tensor equivalent to the
diagonal one exactly when its scalar is `1 / 2` and some element does not pair to `1` with itself.
-/
theorem isTensorEquivalent_kleinDatum_iff (d : Datum k (Multiplicative (ZMod 2 × ZMod 2))) :
    TensorCat.IsTensorEquivalent k (TY (kleinDatum k)).1 (TY d).1 ↔
      d.τ = 1 / 2 ∧ ∃ a, d.χ a a ≠ 1 := by
  rw [← exists_mulEquiv_kleinDatum_iff]
  exact _root_.TambaraYamagami.isTensorEquivalent_iff (kleinDatum k) d

end Classification

section Category

variable (k : Type v) [Field k] [NeZero (2 : k)]

/-- The hyperbolic datum of the Klein four-group: `χ(x, y) = (-1) ^ (x₁ y₂ + x₂ y₁)`, `τ = 1 / 2`.
-/
def hyperbolicDatum : Datum k (Multiplicative (ZMod 2 × ZMod 2)) where
  χ := formBicharacter (fun x y => x.1 * y.2 + x.2 * y.1)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring) (signChar k)
  symm a b := by
    change signChar k _ = signChar k _
    congr 1
    ring
  nondegenerate a ha := by
    have h1 := (signChar_eq_one_iff two_ne_zero _).1 (ha (Multiplicative.ofAdd (1, 0)))
    have h2 := (signChar_eq_one_iff two_ne_zero _).1 (ha (Multiplicative.ofAdd (0, 1)))
    simp only [toAdd_ofAdd, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Multiplicative.toAdd.injective (Prod.ext h2 h1)
  τ := (kleinDatum k).τ
  tau_sq := (kleinDatum k).tau_sq

/-- Non-example. The category of the hyperbolic datum is not tensor equivalent to the diagonal
one. -/
theorem not_isTensorEquivalent_hyperbolicDatum :
    ¬ TensorCat.IsTensorEquivalent k (TY (kleinDatum k)).1 (TY (hyperbolicDatum k)).1 := by
  rw [isTensorEquivalent_kleinDatum_iff]
  rintro ⟨-, a, ha⟩
  have h0 : ∀ x : ZMod 2 × ZMod 2, x.1 * x.2 + x.2 * x.1 = 0 := by decide
  exact ha ((signChar_eq_one_iff two_ne_zero _).2 (h0 a.toAdd))

/-- Value. In the category of the diagonal datum the simple object `m` has Frobenius–Perron
dimension `2`. -/
theorem FPdim_kleinDatum :
    TensorCat.FPdim ((_root_.TambaraYamagami.realization (kleinDatum k)).X none) = 2 := by
  rw [_root_.TambaraYamagami.FPdim_X_none, Fintype.card_multiplicative, Fintype.card_prod,
    ZMod.card, show ((2 * 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

attribute [local instance] _root_.TambaraYamagami.isFusion in
/-- Value. Over an algebraically closed field the category of the diagonal datum has
Frobenius–Perron dimension `8`. -/
theorem FPdimCat_kleinDatum [IsAlgClosed k] :
    TensorCat.FPdimCat k (TY (kleinDatum k)).1 = 8 := by
  rw [_root_.TambaraYamagami.FPdimCat_TY, Fintype.card_multiplicative, Fintype.card_prod,
    ZMod.card]
  norm_num

/-- Value. In the category of the diagonal datum the zigzag of the simple object `m` through the
associativity constraint of `m`, `m`, `m` is `1 / 2`, for every inclusion of the unit object in
`m ⊗ m` and every retraction of it. -/
theorem zigzag_kleinDatum (m : (TY (kleinDatum k)).1)
    (hm : m = (_root_.TambaraYamagami.realization (kleinDatum k)).X none)
    {ι : 𝟙_ (TY (kleinDatum k)).1 ⟶ m ⊗ m} {π : m ⊗ m ⟶ 𝟙_ (TY (kleinDatum k)).1}
    (h : ι ≫ π = 𝟙 _) :
    (λ_ m).inv ≫ ι ▷ m ≫ (α_ m m m).hom ≫ m ◁ π ≫ (ρ_ m).hom = (1 / 2 : k) • 𝟙 m := by
  subst hm
  exact _root_.TambaraYamagami.zigzagEnd_eq (kleinDatum k) h

end Category

end Published3.TambaraYamagami
