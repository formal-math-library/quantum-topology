/-
Tests for powers of primitive elements.
-/
import Canon.GroupTheory.PrimitiveElement.Sanity
import Canon.Knot.DoublyPrimitive
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Published3.Heegaard.PrimitivePower

/-!
# Tests for `Published3.IsPrimitivePower`

* The curve `z ↦ z ^ n` in the circle, the core of a solid torus, is the `k`-th power of a
  primitive element exactly for `n = k` and `n = -k`.
* The primitive curves of a handlebody are the curves with exponent one.
* Curves with exponent zero are null-homotopic.
* The exponent is determined by the curve up to its sign, and freely homotopic curves have the same
  exponents.
* A curve whose class is a commutator other than the identity is no such power, and neither is any
  curve of a simply connected space.
-/

namespace Published3.PrimitivePowerSanity

open FundamentalGroup IsFreeGroup IsFreeGroup.IsPrimitiveElementSanity Multiplicative
open scoped Manifold ContDiff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Any element that represents the curve, at any base point, is the power of a primitive one. -/
theorem iff_of_representsLoop {x₀ : X} {c : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (h : RepresentsLoop c γ) (k : ℤ) :
    IsPrimitivePower γ k ↔ ∃ g : FundamentalGroup X x₀, IsPrimitiveElement g ∧ c = g ^ k := by
  obtain ⟨q, hq⟩ := h
  let e := fundamentalGroupMulEquivOfPath q
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨a, ha⟩ := isConj_iff.1 (h.isConj (representsLoop_circleClass γ))
    refine ⟨e.symm (a * g * a⁻¹), isPrimitiveElement_map e.symm (isPrimitiveElement_conj a hg),
      e.injective ?_⟩
    rw [map_zpow, e.apply_symm_apply, conj_zpow, ha]
    exact hq
  · rintro ⟨g, hg, rfl⟩
    refine ⟨e g, isPrimitiveElement_map e hg, ?_⟩
    rw [← map_zpow]
    exact hq ▸ representsLoop_circleClass γ

/-- The class of `z ↦ z ^ n` has winding number `n`. -/
theorem winding_zpowMap (n : ℤ) :
    Circle.fundamentalGroupEquiv _ (circleClass (Circle.zpowMap n)) = ofAdd n := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (circleLoop (Circle.zpowMap n))
    ⟨fun s => n * (2 * Real.pi * s), by fun_prop⟩ (fun s => ?_) n).2 (by simp)
  change Circle.exp (n * (2 * Real.pi * s)) = Circle.exp (2 * Real.pi * s) ^ n
  rw [← Circle.exp_zsmul, zsmul_eq_mul]

/-- **The curve that runs `n` times around the circle is a `k`-th power exactly for `n = ±k`.** -/
theorem zpowMap_iff (n k : ℤ) :
    IsPrimitivePower (Circle.zpowMap n) k ↔ n = k ∨ n = -k := by
  let e := Circle.fundamentalGroupEquiv (Circle.zpowMap n 1)
  rw [iff_of_representsLoop (representsLoop_circleClass _)]
  constructor
  · rintro ⟨g, hg, h⟩
    have h1 : n = k * toAdd (e g) := by
      have h2 := congrArg (fun x => toAdd (e x)) h
      simp only [map_zpow, toAdd_zpow, smul_eq_mul] at h2
      rwa [show e (circleClass (Circle.zpowMap n)) = ofAdd n from winding_zpowMap n,
        toAdd_ofAdd] at h2
    rcases (isPrimitiveElement_ofAdd_iff (toAdd (e g))).1 ((isPrimitiveElement_map_iff e g).2 hg)
      with h3 | h3 <;> rw [h3] at h1
    · exact Or.inl (by simpa using h1)
    · exact Or.inr (by simpa using h1)
  · intro h
    have key : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → n = k * ε →
        ∃ g, IsPrimitiveElement g ∧ circleClass (Circle.zpowMap n) = g ^ k := fun ε hε hn =>
      ⟨e.symm (ofAdd ε), isPrimitiveElement_map e.symm ((isPrimitiveElement_ofAdd_iff ε).2 hε),
        e.injective (by
          rw [map_zpow, e.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, ← hn]
          exact winding_zpowMap n)⟩
    rcases h with h | h
    · exact key 1 (Or.inl rfl) (by simpa using h)
    · exact key (-1) (Or.inr rfl) (by simpa using h)

/-- **The primitive curves of a handlebody are the case of exponent one.** -/
theorem isPrimitiveCurve_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {H : Set M} {K : Knot.Link (𝓡 3) M 1}
    {γ : C(Circle, H)} (h : ∀ t, (γ (Circle.exp t) : M) = K 0 t) :
    Manifold3.IsPrimitiveCurve H K ↔ IsPrimitivePower γ 1 := by
  have hK : ∀ t, K 0 t ∈ H := fun t => h t ▸ (γ _).2
  have hc : RepresentsLoop
      (fromPath (Path.Homotopic.Quotient.mk (Manifold3.curveLoop H K hK))) γ :=
    representsLoop_fromPath _ γ fun s => Subtype.ext (h _)
  rw [iff_of_representsLoop hc]
  simp only [zpow_one, exists_eq_right']
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hK, h⟩⟩

/-- The exponent is determined up to sign only: the inverse of a primitive element is primitive. -/
theorem neg_iff (γ : C(Circle, X)) (k : ℤ) : IsPrimitivePower γ (-k) ↔ IsPrimitivePower γ k := by
  have key : ∀ m : ℤ, IsPrimitivePower γ m → IsPrimitivePower γ (-m) := fun m ⟨g, hg, h⟩ =>
    ⟨g⁻¹, isPrimitiveElement_inv hg, by rwa [inv_zpow, ← zpow_neg, neg_neg]⟩
  exact ⟨fun h => by simpa using key _ h, key k⟩

/-- **Up to its sign the exponent is determined by the curve.** -/
theorem eq_or_eq_neg {γ : C(Circle, X)} {k l : ℤ} (hk : IsPrimitivePower γ k)
    (hl : IsPrimitivePower γ l) : k = l ∨ k = -l := by
  have key : ∀ {m n : ℤ}, IsPrimitivePower γ m → IsPrimitivePower γ n → n ∣ m := by
    intro m n hm hn
    obtain ⟨g, hg, h⟩ := (iff_of_representsLoop (representsLoop_circleClass γ) m).1 hm
    obtain ⟨g', -, h'⟩ := (iff_of_representsLoop (representsLoop_circleClass γ) n).1 hn
    obtain ⟨φ, hφ⟩ := exists_hom_eq_one hg
    have h2 := congrArg (fun x => toAdd (φ x)) (h.symm.trans h')
    simp only [map_zpow, hφ, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at h2
    exact ⟨_, h2⟩
  exact Int.natAbs_eq_natAbs_iff.1
    (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.2 (key hl hk)) (Int.natAbs_dvd_natAbs.2 (key hk hl)))

/-- Freely homotopic curves are powers of primitive elements together. -/
theorem of_homotopic {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') {k : ℤ}
    (hγ : IsPrimitivePower γ k) : IsPrimitivePower γ' k := by
  obtain ⟨g, hg, hk⟩ := hγ
  exact (iff_of_representsLoop (hk.of_homotopic h) k).2 ⟨g, hg, rfl⟩

/-- The curves of exponent zero are null-homotopic. -/
theorem nullhomotopic_of_zero {γ : C(Circle, X)} (h : IsPrimitivePower γ 0) : γ.Nullhomotopic := by
  obtain ⟨g, -, h⟩ := h
  exact (representsLoop_one_iff.1 (by simpa using h)).2

/-- **A curve whose class is a commutator is no such power, unless it is null-homotopic.** -/
theorem not_of_commutator {γ : C(Circle, X)} {x₀ : X} {a b : FundamentalGroup X x₀}
    (h : RepresentsLoop (a * b * a⁻¹ * b⁻¹) γ) (h1 : ¬ γ.Nullhomotopic) (k : ℤ) :
    ¬ IsPrimitivePower γ k := by
  rw [iff_of_representsLoop h]
  rintro ⟨g, hg, hk⟩
  obtain ⟨φ, hφ⟩ := exists_hom_eq_one hg
  have h2 := congrArg (fun x => toAdd (φ x)) hk
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, map_zpow, hφ, toAdd_zpow, toAdd_ofAdd,
    smul_eq_mul, mul_one] at h2
  obtain rfl : k = 0 := by rw [← h2]; ring
  exact h1 (h.eq_one_iff_nullhomotopic.1 (by simpa using hk))

/-- A simply connected space has no such curves: its group has no primitive element. -/
theorem not_of_simplyConnectedSpace [SimplyConnectedSpace X] (γ : C(Circle, X)) (k : ℤ) :
    ¬ IsPrimitivePower γ k := fun ⟨g, hg, _⟩ =>
  not_isPrimitiveElement_one (Subsingleton.elim g 1 ▸ hg)

end Published3.PrimitivePowerSanity
