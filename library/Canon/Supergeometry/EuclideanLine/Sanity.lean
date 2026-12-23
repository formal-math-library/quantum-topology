/-
Tests for the super Euclidean line and its isometries.
-/
import Canon.Supergeometry.EuclideanLine
import Canon.Lemmas.Supergeometry.SuperDomain

/-!
# Tests for `LinePoint` and `LineIsometry`

The group law and the action in coordinates; the invariant `t' - t - θ θ'` of two points and the
transitivity of the group; odd translations generate time translations and do not commute;
reflections; points with given coordinates; neither a time nor its shift may be odd, and a sign must
square to one.
-/

noncomputable section

section Tests

open TopologicalSpace Set

universe u

namespace SuperCommAlgebra.LineSanity

variable {A : SuperCommAlgebra.{u}}

/-- The isometry with shift `a`, odd translation `η` and sign `s`. -/
def mkIsometry (a η s : A) (ha : A.parity a = a) (hη : A.parity η = -η) (hs : A.parity s = s)
    (hss : s * s = 1) : LineIsometry A :=
  ⟨a, OddIsometry.ofParts s η hs hss hη, ha⟩

/-- The exterior algebra on `q` generators, as the algebra of a base without even directions. -/
def grassmann (q : ℕ) : SuperCommAlgebra.{0} where
  carrier := ExteriorAlgebra ℝ (Fin q → ℝ)
  parity := AlgEquiv.ofBijective CliffordAlgebra.involute
    CliffordAlgebra.involute_involutive.bijective
  parity_parity a := CliffordAlgebra.involute_involutive a
  even_comm a b h := Supermanifold.exterior_even_comm a b h
  odd_comm a b h := Supermanifold.exterior_odd_comm a b h

/-- A generator of the exterior algebra. -/
def gen {q : ℕ} (i : Fin q) : grassmann q :=
  ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ))

theorem parity_gen {q : ℕ} (i : Fin q) : (grassmann q).parity (gen i) = -gen i :=
  CliffordAlgebra.involute_ι _

theorem gen_mul_gen_ne_zero : (gen 0 * gen 1 : grassmann 2) ≠ 0 := by
  intro h
  apply one_ne_zero (α := ℝ)
  let b : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
  have e : ExteriorAlgebra.ιMulti ℝ 2 b = (gen 0 * gen 1 : grassmann 2) := by
    simp [ExteriorAlgebra.ιMulti_apply, gen, b]
    rfl
  let f : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    ExteriorAlgebra.liftAlternating (Function.update 0 2 (Pi.basisFun ℝ (Fin 2)).det)
  have : f (ExteriorAlgebra.ιMulti ℝ 2 b) = 1 := by
    rw [ExteriorAlgebra.liftAlternating_apply_ιMulti, Function.update_self]
    have hb : b = Pi.basisFun ℝ (Fin 2) := funext fun i => by simp [b, Pi.basisFun_apply]
    rw [hb, Module.Basis.det_self]
  rw [← this, e, h]
  exact map_zero f

/-- The group law: shifts add up to the product of the first odd translation with the second one
reflected. -/
theorem mul_spec : ∀ {A : SuperCommAlgebra.{0}} (a η s b η' s' : A) (ha hη hs hss hb hη' hs' hss'),
    (mkIsometry a η s ha hη hs hss * mkIsometry b η' s' hb hη' hs' hss').shift =
        a + b + η * (s * η') ∧
      (mkIsometry a η s ha hη hs hss * mkIsometry b η' s' hb hη' hs' hss').translation =
        η + s * η' ∧
      (mkIsometry a η s ha hη hs hss * mkIsometry b η' s' hb hη' hs' hss').sign = s * s' := by
  intro A a η s b η' s' ha hη hs hss hb hη' hs' hss'
  exact ⟨rfl, rfl, rfl⟩

/-- The inverse in coordinates, in the group of isometries. -/
theorem group_inv_spec : ∀ {A : SuperCommAlgebra.{0}} (g : LineIsometry A),
    g⁻¹.shift = -g.shift ∧ g⁻¹.sign = g.sign ∧ g⁻¹.translation = -(g.sign * g.translation) ∧
      g * g⁻¹ = 1 ∧ g ^ (2 : ℤ) = g * g ∧ g ^ (-1 : ℤ) = g⁻¹ ∧ (1 : LineIsometry A).shift = 0 ∧ (1 : LineIsometry A).translation = 0 := by
  intro A g
  have hs : (g.oddIsometry⁻¹).sign = g.oddIsometry.sign := by
    have h := congrArg OddIsometry.sign (inv_mul_cancel g.oddIsometry)
    rw [OddIsometry.sign_mul, OddIsometry.sign_one] at h
    calc (g.oddIsometry⁻¹).sign
        = (g.oddIsometry⁻¹).sign * (g.oddIsometry.sign * g.oddIsometry.sign) := by
          rw [g.oddIsometry.sign_mul_sign, mul_one]
      _ = g.oddIsometry.sign := by rw [← mul_assoc, h, one_mul]
  refine ⟨rfl, hs, ?_, mul_inv_cancel g, zpow_two g, zpow_neg_one g, rfl, rfl⟩
  have h := congrArg OddIsometry.translation (inv_mul_cancel g.oddIsometry)
  rw [OddIsometry.translation_mul, OddIsometry.translation_one, hs] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The action in coordinates. -/
theorem apply_spec : ∀ {A : SuperCommAlgebra.{0}} (a η s : A) (ha hη hs hss) (p : LinePoint A),
    ((mkIsometry a η s ha hη hs hss).apply p).time = a + p.time + η * (s * p.odd) ∧
      ((mkIsometry a η s ha hη hs hss).apply p).odd = η + s * p.odd :=
  fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-- The action is compatible with the product. -/
theorem apply_mul_spec : ∀ {A : SuperCommAlgebra.{0}} (g h : LineIsometry A) (p : LinePoint A),
    (g * h).apply p = g.apply (h.apply p) :=
  fun g h p => LineIsometry.apply_mul g h p

theorem interval_aux (η s θ θ' : A) (hη : A.parity η = -η) (hs : A.parity s = s) (hss : s * s = 1)
    (hθ : A.parity θ = -θ) :
    η * (s * θ') - η * (s * θ) - (η + s * θ) * (η + s * θ') = -(θ * θ') := by
  have c : ∀ b, s * b = b * s := fun b => A.even_comm _ b hs
  have hηη : η * η = 0 := by
    have h : η * η = -(η * η) := by
      conv_lhs => rw [A.odd_comm _ _ hη, hη, neg_mul]
    have h₂ : (2 : ℝ) • (η * η) = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero
  have h₁ : s * θ * η = -(η * (s * θ)) := by
    have : A.parity (s * θ) = -(s * θ) := by rw [map_mul, hs, hθ, mul_neg]
    rw [A.odd_comm _ η this, hη, neg_mul]
  have h₂ : s * θ * (s * θ') = θ * θ' := by
    rw [c θ, mul_assoc, ← mul_assoc s, hss, one_mul]
  rw [add_mul, mul_add, mul_add, hηη, h₁, h₂]
  abel

/-- The isometries preserve the interval `t' - t - θ θ'` of two points. -/
theorem interval_invariant : ∀ {A : SuperCommAlgebra.{0}} (g : LineIsometry A) (p q : LinePoint A),
    (g.apply q).time - (g.apply p).time - (g.apply p).odd * (g.apply q).odd =
      q.time - p.time - p.odd * q.odd := by
  intro A g p q
  have h := interval_aux g.translation g.sign p.odd q.odd g.oddIsometry.parity_translation
    g.oddIsometry.parity_sign g.oddIsometry.sign_mul_sign p.parity_odd
  simp only [LineIsometry.apply]
  calc g.shift + q.time + g.translation * (g.sign * q.odd) -
        (g.shift + p.time + g.translation * (g.sign * p.odd)) -
        (g.translation + g.sign * p.odd) * (g.translation + g.sign * q.odd)
      = q.time - p.time + (g.translation * (g.sign * q.odd) - g.translation * (g.sign * p.odd) -
          (g.translation + g.sign * p.odd) * (g.translation + g.sign * q.odd)) := by abel
    _ = q.time - p.time - p.odd * q.odd := by rw [h]; abel

/-- Any point moves to any other by an isometry. -/
theorem exists_apply_eq : ∀ {A : SuperCommAlgebra.{0}} (p q : LinePoint A),
    ∃ g : LineIsometry A, g.apply p = q := by
  intro A p q
  have hη : A.parity (q.odd - p.odd) = -(q.odd - p.odd) := by
    rw [map_sub, q.parity_odd, p.parity_odd]; abel
  have hc : A.parity ((q.odd - p.odd) * p.odd) = (q.odd - p.odd) * p.odd := by
    rw [map_mul, hη, p.parity_odd, neg_mul_neg]
  refine ⟨mkIsometry (q.time - p.time - (q.odd - p.odd) * p.odd) (q.odd - p.odd) 1 ?_ hη
    (map_one _) (one_mul _), LinePoint.ext ?_ ?_⟩
  · rw [map_sub, map_sub, q.parity_time, p.parity_time, hc]
  · rw [(apply_spec _ _ _ _ _ _ _ p).1, one_mul]; abel
  · rw [(apply_spec _ _ _ _ _ _ _ p).2, one_mul]; abel

/-- The isometries of the group that fix every point are trivial, over every algebra with an
origin: the action is faithful. -/
theorem eq_one_of_apply_eq : ∀ {A : SuperCommAlgebra.{0}} (g : LineIsometry A),
    (∀ p, g.apply p = p) → g.sign = 1 → g = 1 := by
  intro A g h hs
  let o : LinePoint A := ⟨0, 0, map_zero _, by rw [map_zero, neg_zero]⟩
  have h₁ : g.shift = 0 := by
    have := congrArg LinePoint.time (h o)
    simpa [LineIsometry.apply, o] using this
  have h₂ : g.translation = 0 := by
    have := congrArg LinePoint.odd (h o)
    simpa [LineIsometry.apply, o] using this
  exact LineIsometry.ext h₁ (OddIsometry.ext hs h₂)

/-- The odd translation of `ℝ^{1|1}` by a generator of the exterior algebra. -/
def oddShift (i : Fin 2) : LineIsometry (grassmann 2) :=
  mkIsometry 0 (gen i) 1 (map_zero _) (parity_gen i) (map_one _) (one_mul _)

/-- Two odd translations compose to one by `η + η'` and a shift of time by `η η'`, which is not
zero: the odd translations generate those of time. -/
theorem oddShift_mul_oddShift : (oddShift 0 * oddShift 1).shift = gen 0 * gen 1 ∧
    (oddShift 0 * oddShift 1).shift ≠ 0 ∧ (oddShift 0 * oddShift 0).shift = 0 := by
  have h : ∀ i j, (oddShift i * oddShift j).shift = gen i * gen j := fun i j => by
    show 0 + 0 + gen i * (1 * gen j) = _
    rw [one_mul, add_zero, zero_add]
  exact ⟨h 0 1, by rw [h]; exact gen_mul_gen_ne_zero, by
    rw [h]; exact ExteriorAlgebra.ι_sq_zero _⟩

/-- Odd translations do not commute: exchanging two negates the shift. -/
theorem oddShift_not_comm : (oddShift 1 * oddShift 0).shift = -(oddShift 0 * oddShift 1).shift ∧
    oddShift 0 * oddShift 1 ≠ oddShift 1 * oddShift 0 := by
  have h : ∀ i j, (oddShift i * oddShift j).shift = gen i * gen j := fun i j => by
    show 0 + 0 + gen i * (1 * gen j) = _
    rw [one_mul, add_zero, zero_add]
  have e : (gen 1 * gen 0 : grassmann 2) = -(gen 0 * gen 1) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  refine ⟨by rw [h, h, e], fun hc => gen_mul_gen_ne_zero ?_⟩
  have hs := congrArg LineIsometry.shift hc
  rw [h, h, e] at hs
  have h₂ : (2 : ℝ) • (gen 0 * gen 1 : grassmann 2) = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hs
  exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero

/-- The reflection negates the odd coordinate, keeps the time, squares to one and conjugates an
odd translation to its negative. -/
theorem reflection_spec : ∀ {A : SuperCommAlgebra.{0}} (p : LinePoint A) (η : A)
    (hη : A.parity η = -η),
    let r := LineIsometry.reflection (-1 : A) (by simp) (by simp)
    (r.apply p).time = p.time ∧ (r.apply p).odd = -p.odd ∧ r * r = 1 ∧
      r * mkIsometry 0 η 1 (map_zero _) hη (map_one _) (one_mul _) * r =
        mkIsometry 0 (-η) 1 (map_zero _) (by rw [map_neg, hη]) (map_one _) (one_mul _) := by
  intro A p η hη
  refine ⟨?_, ?_, LineIsometry.ext ?_ (OddIsometry.ext ?_ ?_),
    LineIsometry.ext ?_ (OddIsometry.ext ?_ ?_)⟩ <;>
    simp [LineIsometry.reflection, LineIsometry.apply, LineIsometry.translation,
      LineIsometry.sign, mkIsometry]

/-- A time is even: a generator is none. -/
theorem time_ne_gen : ∀ p : LinePoint (grassmann 2), p.time ≠ gen 0 := by
  intro p h
  apply gen_mul_gen_ne_zero
  have hp := p.parity_time
  rw [h, parity_gen] at hp
  have h₂ : (2 : ℝ) • (gen 0 : grassmann 2) = 0 := by
    rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp hp
  rw [(smul_eq_zero.mp h₂).resolve_left two_ne_zero, zero_mul]

/-- A shift of time is even: a generator is none. -/
theorem shift_ne_gen : ∀ g : LineIsometry (grassmann 2), g.shift ≠ gen 0 := by
  intro g h
  apply gen_mul_gen_ne_zero
  have hg := g.parity_shift
  rw [h, parity_gen] at hg
  have h₂ : (2 : ℝ) • (gen 0 : grassmann 2) = 0 := by
    rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp hg
  rw [(smul_eq_zero.mp h₂).resolve_left two_ne_zero, zero_mul]

/-- The odd coordinate is odd: one is none. -/
theorem odd_ne_one : ∀ p : LinePoint (grassmann 2), p.odd ≠ 1 := by
  intro p h
  apply gen_mul_gen_ne_zero
  have hp := p.parity_odd
  rw [h, map_one] at hp
  have h₂ : (2 : ℝ) • (1 : grassmann 2) = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hp
  rw [← one_mul (gen 0 * gen 1), (smul_eq_zero.mp h₂).resolve_left two_ne_zero, zero_mul]

/-- No isometry dilates: a sign squares to one. -/
theorem sign_ne_two : ∀ g : LineIsometry (grassmann 2), g.sign ≠ 2 := by
  intro g h
  apply gen_mul_gen_ne_zero
  have hs := g.oddIsometry.sign_mul_sign
  rw [LineIsometry.sign] at h
  rw [h] at hs
  have h₃ : (3 : ℝ) • (1 : grassmann 2) = 0 := by
    have : (2 : grassmann 2) * 2 - 1 = 0 := sub_eq_zero.mpr hs
    rw [← this]
    norm_num [Algebra.smul_def, map_ofNat]
  rw [← one_mul (gen 0 * gen 1), (smul_eq_zero.mp h₃).resolve_left three_ne_zero, zero_mul]

/-- Every even element is a shift: the group is `1|1`-dimensional. -/
theorem exists_isometry : ∀ {A : SuperCommAlgebra.{0}} (a η : A), A.parity a = a → A.parity η = -η →
    ∃ g : LineIsometry A, g.shift = a ∧ g.translation = η ∧ g.sign = 1 :=
  fun a η ha hη => ⟨mkIsometry a η 1 ha hη (map_one _) (one_mul _), rfl, rfl, rfl⟩

/-- Homomorphisms of superalgebras respect product and action. -/
theorem map_spec : ∀ {A B : SuperCommAlgebra.{0}} (f : Hom A B) (g h : LineIsometry A)
    (p : LinePoint A), (g * h).map f = g.map f * h.map f ∧
      (g.apply p).map f = (g.map f).apply (p.map f) := by
  intro A B f g h p
  refine ⟨LineIsometry.ext ?_ (OddIsometry.ext ?_ ?_), LineIsometry.map_apply f g p⟩ <;>
    simp [LineIsometry.map, LineIsometry.translation, LineIsometry.sign, OddIsometry.map,
      map_add, map_mul]

/-- Every pair of an even and an odd element is a point, such as time `ξ₀ ξ₁` and odd part `ξ₀`,
which differs from the origin in both coordinates. -/
theorem exists_point : (∀ {A : SuperCommAlgebra.{0}} (a η : A), A.parity a = a → A.parity η = -η →
    ∃ p : LinePoint A, p.time = a ∧ p.odd = η) ∧
      ∃ p : LinePoint (grassmann 2), p.time = gen 0 * gen 1 ∧ p.odd = gen 0 ∧ p.time ≠ 0 := by
  refine ⟨fun a η ha hη => ⟨⟨a, η, ha, hη⟩, rfl, rfl⟩,
    ⟨gen 0 * gen 1, gen 0, ?_, parity_gen 0⟩, rfl, rfl, gen_mul_gen_ne_zero⟩
  rw [map_mul, parity_gen, parity_gen, neg_mul_neg]

end SuperCommAlgebra.LineSanity

namespace Supermanifold.BodySanity

/-- The body of a constant is the constant and that of an odd function is zero. -/
theorem body_spec : ∀ {S : Supermanifold.{0}} (r : ℝ) (a : S.functions ⊤) (x : S.space),
    (S.functions ⊤).parity a = -a →
      body (algebraMap ℝ (S.functions ⊤) r) x = r ∧ body a x = 0 := by
  intro S r a x ha
  refine ⟨by simp [body], ?_⟩
  have h := S.chartEval_parity x (S.mem_chartDomain x) (V := ⊤) trivial a
  rw [ha, map_neg] at h
  have h' := congrArg ExteriorAlgebra.algebraMapInv h
  rw [map_neg, show ExteriorAlgebra.algebraMapInv (CliffordAlgebra.involute
      (S.chartEval x (S.mem_chartDomain x) (V := ⊤) trivial a)) =
    ExteriorAlgebra.algebraMapInv (S.chartEval x (S.mem_chartDomain x) (V := ⊤) trivial a) from by
      generalize S.chartEval x (S.mem_chartDomain x) (V := ⊤) trivial a = w
      induction w using ExteriorAlgebra.induction with
      | algebraMap r => simp
      | ι v => simp [CliffordAlgebra.involute_ι, ExteriorAlgebra.algebraMapInv]
      | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]] at h'
  exact CharZero.neg_eq_self_iff.mp h'

/-- The body is multiplicative. -/
theorem body_mul : ∀ {S : Supermanifold.{0}} (a b : S.functions ⊤) (x : S.space),
    body (a * b) x = body a x * body b x := by
  intro S a b x
  simp [body]

/-- The body at a point depends on the function near this point only. -/
theorem body_local : ∀ {S : Supermanifold.{0}} (U : Opens S.space) (a b : S.functions ⊤),
    S.restrict (le_top : U ≤ ⊤) a = S.restrict le_top b → ∀ x ∈ U, body a x = body b x := by
  intro S U a b h x hx
  rw [body, body, ← S.chartEval_restrict x (le_top : U ≤ ⊤) (S.mem_chartDomain x) hx, h,
    S.chartEval_restrict]

end Supermanifold.BodySanity

end Tests

end
