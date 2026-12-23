import Canon.Lemmas.Knot.GroupHomCount
import Canon.Lemmas.Skein.FirstCohomologyLoopClass
import Canon.Skein.NonSemisimple.SolidTorus
import Canon.Skein.NonSemisimple.SolidTorus.Widening.FurtherChecks
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.NumberTheory.Real.Irrational

open Set Topology CategoryTheory unitInterval QuantumSl2

noncomputable section

local notation "ℂ₂" => ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)
local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)
local notation "⓪" =>
  (Subtype.mk (0 : ℂ) (Metric.mem_closedBall_self zero_le_one) : Metric.closedBall (0 : ℂ) 1)

namespace QuantumSl2

/-- `expPiIHom` sends the class of `z` to `e^{π√−1 z}`. -/
theorem expPiIHom_coe (z : ℂ) :
    ((Additive.toMul (expPiIHom (z : ℂ₂)) : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I * z) := by
  rw [expPiIHom, QuotientAddGroup.lift_mk]; rfl

end QuantumSl2

namespace FirstCohomologyClass

variable {X : Type*} [TopologicalSpace X]

/-- `φ_ω(h) = √−1` when `⟨ω, h⟩ = ½`. -/
theorem holonomy_toFun_of_eq_half (ω : FirstCohomologyClass X ℂ₂) {x : X} (γ : Path x x)
    (h : ω.toFun γ = ((1 / 2 : ℂ) : ℂ₂)) :
    ((Additive.toMul (ω.holonomy.toFun γ) : ℂˣ) : ℂ) = Complex.I := by
  show ((Additive.toMul (expPiIHom (ω.toFun γ)) : ℂˣ) : ℂ) = _
  rw [h, expPiIHom, QuotientAddGroup.lift_mk]
  show Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) = Complex.I
  rw [show (Real.pi : ℂ) * Complex.I * (1 / 2) = Real.pi / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- `φ_ω(h) = −1` when `⟨ω, h⟩ = 1`. -/
theorem holonomy_toFun_of_eq_one (ω : FirstCohomologyClass X ℂ₂) {x : X} (γ : Path x x)
    (h : ω.toFun γ = ((1 : ℂ) : ℂ₂)) :
    ((Additive.toMul (ω.holonomy.toFun γ) : ℂˣ) : ℂ) = -1 := by
  show ((Additive.toMul (expPiIHom (ω.toFun γ)) : ℂˣ) : ℂ) = _
  rw [h, expPiIHom, QuotientAddGroup.lift_mk]
  show Complex.exp (Real.pi * Complex.I * (1 : ℂ)) = -1
  rw [mul_one, Complex.exp_pi_mul_I]

/-- A class `ω'` read as a homomorphism `π₁(X, x) → A`. -/
def loopHom {A : Type*} [AddCommGroup A] (ω' : FirstCohomologyClass X A) (x : X) :
    FundamentalGroup X x →* Multiplicative A :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (Quotient.lift (s := Path.Homotopic.setoid x x)
    (fun γ => ω'.toFun γ) (fun _ _ h => ω'.homotopic h) g)) fun g h => by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep (s := Path.Homotopic.setoid x x) g
    obtain ⟨q, rfl⟩ := Quotient.exists_rep (s := Path.Homotopic.setoid x x) h
    show Multiplicative.ofAdd (ω'.toFun (q.trans p)) =
      Multiplicative.ofAdd (ω'.toFun p) * Multiplicative.ofAdd (ω'.toFun q)
    rw [ω'.trans, add_comm, ofAdd_add]

/-- A class taking the integral value `1` on a loop that some class detects (so nonzero in `H₁`)
is not irrational. -/
theorem not_isIrrational_of_toFun_eq_one (ω : FirstCohomologyClass X ℂ₂) {A : Type*}
    [AddCommGroup A] (ω' : FirstCohomologyClass X A) {x : X} (γ : Path x x)
    (h1 : ω.toFun γ = ((1 : ℂ) : ℂ₂)) (h' : ω'.toFun γ ≠ 0) : ¬ ω.IsIrrational := fun hω => h' <| by
  have h := congrArg (Abelianization.lift (loopHom ω' x)) (hω x γ ⟨1, by rw [h1]; simp⟩)
  rw [Abelianization.lift_apply_of, map_one] at h
  change Multiplicative.ofAdd (ω'.toFun γ) = 1 at h
  exact ofAdd_eq_one.1 h

/-- A class with the rational value `½` on a loop detected by an integral class is not
irrational (it is `1` on the doubled loop, still nonzero in `H₁`). -/
theorem not_isIrrational_of_toFun_eq_half (ω : FirstCohomologyClass X ℂ₂)
    (ω' : FirstCohomologyClass X ℤ) {x : X} (γ : Path x x) (hh : ω.toFun γ = ((1 / 2 : ℂ) : ℂ₂))
    (h' : ω'.toFun γ ≠ 0) : ¬ ω.IsIrrational :=
  not_isIrrational_of_toFun_eq_one ω ω' (γ.trans γ)
    (by rw [ω.trans, hh, ← QuotientAddGroup.mk_add]; norm_num) (by rw [ω'.trans]; omega)

/-- On a simply connected space (`H₁ = 0`) every class, even `0`, is irrational. -/
theorem isIrrational_of_simplyConnected [SimplyConnectedSpace X] (ω : FirstCohomologyClass X ℂ₂) :
    ω.IsIrrational := fun x γ _ => by
  rw [Subsingleton.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) 1, map_one]

end FirstCohomologyClass

namespace FirstCohomologyClass

/-! ### The classes as homomorphisms on the first homology of a path-connected space -/

section FirstHomology

variable {X : Type*} [TopologicalSpace X]

/-- **`φ_ω` on the first homology.**  Let `X` be path-connected with base point `x₀`, and read
`H₁(X; ℤ)` as the abelianised fundamental group at `x₀` (Hurewicz).  The class `ω` is a
homomorphism `⟨ω, -⟩ : H₁(X; ℤ) → ℂ/2ℤ`, and `φ_ω` is a homomorphism `H₁(X; ℤ) → ℂ*`: their
values on the class of a loop at `x₀` are the values of `ω` and of `ω.holonomy` on the loop, and
`φ_ω(h) = e^{π√−1 z}` for every `h` and every complex number `z` that represents `⟨ω, h⟩`
modulo `2ℤ`. -/
theorem exists_addMonoidHom_holonomy [PathConnectedSpace X] (x₀ : X)
    (ω : FirstCohomologyClass X ℂ₂) :
    ∃ (φ : Additive (Abelianization (FundamentalGroup X x₀)) →+ ℂ₂)
      (ψ : Additive (Abelianization (FundamentalGroup X x₀)) →+ Additive ℂˣ),
      (∀ γ : Path x₀ x₀, φ (Additive.ofMul (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = ω.toFun γ) ∧
      (∀ γ : Path x₀ x₀, ψ (Additive.ofMul (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = ω.holonomy.toFun γ) ∧
      ∀ (h : Additive (Abelianization (FundamentalGroup X x₀))) (z : ℂ), (z : ℂ₂) = φ h →
        ((Additive.toMul (ψ h) : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I * z) :=
  ⟨SolidTorusChecks.equivHom x₀ ω, SolidTorusChecks.equivHom x₀ ω.holonomy,
    fun _ => SolidTorusChecks.pairing_ofMul_of x₀ ω _,
    fun _ => SolidTorusChecks.pairing_ofMul_of x₀ ω.holonomy _,
    fun h z hz => SolidTorusChecks.equivHom_holonomy_apply x₀ ω h z hz⟩

/-- **Irrational classes on the first homology.**  Let `X` be path-connected with base point
`x₀`, and read `H₁(X; ℤ)` as the abelianised fundamental group at `x₀` (Hurewicz).  The class
`ω` is a homomorphism `φ : H₁(X; ℤ) → ℂ/2ℤ`, whose value on the class of a loop at `x₀` is the
value of `ω` on the loop, and `ω` is irrational exactly when `φ(h) ∉ ℤ/2ℤ` for every `h ≠ 0`.
The condition bears on the homology classes: a loop which is a commutator is not asked to be
null-homotopic. -/
theorem exists_addMonoidHom_isIrrational_iff [PathConnectedSpace X] (x₀ : X)
    (ω : FirstCohomologyClass X ℂ₂) :
    ∃ φ : Additive (Abelianization (FundamentalGroup X x₀)) →+ ℂ₂,
      (∀ γ : Path x₀ x₀, φ (Additive.ofMul (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = ω.toFun γ) ∧
      (ω.IsIrrational ↔ ∀ h, h ≠ 0 → φ h ∉ range (fun n : ℤ => ((n : ℂ) : ℂ₂))) :=
  ⟨SolidTorusChecks.equivHom x₀ ω, fun _ => SolidTorusChecks.pairing_ofMul_of x₀ ω _,
    SolidTorusChecks.isIrrational_iff x₀ ω⟩

end FirstHomology

/-! ### Examples: the torus with two periods, and real projective three-space -/

/-- Example for `φ_ω`: on the torus `S¹ × S¹`, for the class `ω` with the periods `½` and `0`,
the value of `φ_ω` on the loop once around the first circle is `e^{π√−1/2} = √−1`. -/
theorem holonomy_torusClass_half_torusLoop :
    ((Additive.toMul ((torusClass (((1 / 2 : ℂ)) : ℂ₂) 0).holonomy.toFun
      (FundamentalGroup.torusLoop 0 0 1 0)) : ℂˣ) : ℂ) = Complex.I :=
  holonomy_toFun_of_eq_half _ _
    (by rw [torusClass_toFun_torusLoop, zsmul_zero, add_zero, one_zsmul])

/-- Example on a closed 3-manifold: on real projective three-space, whose first homology is
`ℤ/2`, for the class of order two, `φ_ω` takes the value `e^{π√−1} = −1` on a loop which is not
null-homologous. -/
theorem exists_holonomy_projectiveClass_eq_neg_one
    (P : Manifold3.SphereQuotient Quaternion.signSubgroup) :
    ∃ γ : Path P P,
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ≠ 1 ∧
        ((Additive.toMul (projectiveClass.holonomy.toFun γ) : ℂˣ) : ℂ) = -1 := by
  obtain ⟨γ, h1, hab⟩ := exists_projectiveClass_toFun_eq_one P
  exact ⟨γ, hab, holonomy_toFun_of_eq_one _ γ h1⟩

/-- **Genus one.**  The class of the torus `S¹ × S¹` with the periods `a` and `b` is irrational
exactly when no combination `m • a + n • b`, with integers `m` and `n` not both zero, lies in
`ℤ/2ℤ`: the first homology of the torus is `ℤ²`, and the value of the class on the homology
class with the winding numbers `(m, n)` is `m • a + n • b`. -/
theorem isIrrational_torusClass_iff (a b : ℂ₂) :
    (torusClass a b).IsIrrational ↔
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → ∀ k : ℤ, m • a + n • b ≠ ((k : ℂ) : ℂ₂) := by
  constructor
  · intro h m n hmn k hk
    have h1 := h (Circle.exp 0, Circle.exp 0) (FundamentalGroup.torusLoop 0 0 m n)
      ⟨k, by rw [torusClass_toFun_torusLoop, hk]⟩
    rw [abelianization_of_eq_one_iff_torus, FundamentalGroup.torusEquiv_torusLoop] at h1
    rcases hmn with hm | hn
    · exact hm (Multiplicative.ofAdd.injective (congrArg Prod.fst h1))
    · exact hn (Multiplicative.ofAdd.injective (congrArg Prod.snd h1))
  · rintro h ⟨z, w⟩ γ ⟨k, hk⟩
    rw [abelianization_of_eq_one_iff_torus]
    by_contra hne
    refine h _ _ ?_ k ((torusClass_toFun a b γ).symm.trans hk.symm)
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hne (Prod.ext (Multiplicative.toAdd.injective hcon.1)
      (Multiplicative.toAdd.injective hcon.2))

/-- In terms of complex periods: the class of the torus with the periods `α` and `β` modulo
`2ℤ` is irrational exactly when no `m α + n β`, with integers `m` and `n` not both zero, is an
integer; that is, when `1`, `α` and `β` are linearly independent over `ℚ`. -/
theorem isIrrational_torusClass_mk_iff (α β : ℂ) :
    (torusClass (α : ℂ₂) (β : ℂ₂)).IsIrrational ↔
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → ∀ k : ℤ, (m : ℂ) * α + n * β ≠ k := by
  rw [isIrrational_torusClass_iff]
  refine forall₂_congr fun m n => imp_congr_right fun _ => ?_
  constructor
  · intro h k hk
    refine h k ?_
    rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add,
      zsmul_eq_mul, zsmul_eq_mul, hk]
  · intro h k hk
    rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add,
      QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hk
    obtain ⟨j, hj⟩ := hk
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul] at hj
    refine h (k - 2 * j) ?_
    push_cast
    linear_combination hj

/-- Real example of genus one: the class of the torus with the periods `√2` and `√−1` is
irrational. -/
theorem isIrrational_torusClass_sqrtTwo_I :
    (torusClass (((Real.sqrt 2 : ℝ) : ℂ) : ℂ₂) ((Complex.I : ℂ) : ℂ₂)).IsIrrational := by
  rw [isIrrational_torusClass_mk_iff]
  intro m n hmn k hk
  have him := congrArg Complex.im hk
  have hre := congrArg Complex.re hk
  simp at him hre
  have hm : m ≠ 0 := by
    rcases hmn with h | h
    · exact h
    · exact absurd him h
  exact (irrational_sqrt_two.intCast_mul hm) ⟨k, by rw [Rat.cast_intCast]; exact hre.symm⟩

/-- Failing example of genus one: the class of the torus with the periods `½` and `√−1` is not
irrational: its value on the loop twice around the first circle is `1`. -/
theorem not_isIrrational_torusClass_half_I :
    ¬ (torusClass (((1 / 2 : ℂ)) : ℂ₂) ((Complex.I : ℂ) : ℂ₂)).IsIrrational := by
  rw [isIrrational_torusClass_mk_iff]
  intro h
  exact h 2 0 (Or.inl two_ne_zero) 1 (by push_cast; ring)

/-- Failing example of genus one: the class of the torus with both periods `√2` is not
irrational, although its values on the two circles are not rational: it vanishes on a loop
which is not null-homologous.  The condition bears on every non-zero homology class. -/
theorem not_isIrrational_torusClass_sqrtTwo_sqrtTwo :
    ¬ (torusClass (((Real.sqrt 2 : ℝ) : ℂ) : ℂ₂) (((Real.sqrt 2 : ℝ) : ℂ) : ℂ₂)).IsIrrational := by
  rw [isIrrational_torusClass_mk_iff]
  intro h
  exact h 1 (-1) (Or.inl one_ne_zero) 0 (by push_cast; ring)

/-- Failing example with torsion: on real projective three-space, whose first homology is
`ℤ/2`, the class of order two is not irrational: its value on a loop which is not
null-homologous is `1`, an element of `ℤ/2ℤ`.  It vanishes on no such loop: the condition asks
the values on non-zero homology classes to avoid all of `ℤ/2ℤ`, not only `0`. -/
theorem not_isIrrational_projectiveClass : ¬ projectiveClass.IsIrrational := by
  intro h
  obtain ⟨P⟩ : Nonempty (Manifold3.SphereQuotient Quaternion.signSubgroup) := inferInstance
  obtain ⟨γ, h1, hab⟩ := exists_projectiveClass_toFun_eq_one P
  exact hab (h P γ ⟨1, by rw [h1]; simp⟩)

/-! ### A fundamental group which is not abelian: the complement of the trefoil knot -/

/-- **A space whose fundamental group is not abelian.**  The complement of the trefoil knot in
the 3-sphere has the group `⟨x, y | x² = y³⟩`, which is not abelian, and its first homology is
`ℤ`.  It carries an irrational class, and this class vanishes on a loop which is not
null-homotopic, a commutator: irrationality bears on the homology classes of the loops, and
does not ask the loops on which the class is integral to be null-homotopic. -/
theorem exists_isIrrational_and_toFun_eq_zero_trefoil (h : Int.gcd 2 3 = 1) :
    ∃ ω : FirstCohomologyClass ↥(Knot.torusKnot 2 3 h).complement ℂ₂, ω.IsIrrational ∧
      ∃ (x : ↥(Knot.torusKnot 2 3 h).complement) (γ : Path x x), ω.toFun γ = 0 ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ≠ 1 := by
  have := Knot.Link.pathConnectedSpace_complement_knot (Knot.torusKnot 2 3 h)
  obtain ⟨x₀⟩ : Nonempty ↥(Knot.torusKnot 2 3 h).complement := inferInstance
  obtain ⟨ψ, hψ⟩ :=
    Knot.Link.exists_surjective_fundamentalGroup_complement (Knot.torusKnot 2 3 h) x₀
  have :=
    Knot.Link.isCyclic_abelianization_fundamentalGroup_complement (Knot.torusKnot 2 3 h) x₀
  have hinj : Function.Injective (Abelianization.lift ψ) :=
    (Abelianization.lift ψ).injective_of_surjective_of_isCyclic fun n => by
      obtain ⟨g, rfl⟩ := hψ n
      exact ⟨Abelianization.of g, Abelianization.lift_apply_of _ _⟩
  let φ : Additive (Abelianization
      (FundamentalGroup ↥(Knot.torusKnot 2 3 h).complement x₀)) →+ ℂ₂ :=
    (zmultiplesHom ℂ₂ ((Complex.I : ℂ) : ℂ₂)).comp
      (MonoidHom.toAdditiveLeft (Abelianization.lift ψ))
  refine ⟨(SolidTorusChecks.equivHom x₀).symm φ, ?_, x₀, ?_⟩
  · rw [SolidTorusChecks.isIrrational_iff x₀]
    intro u hu hmem
    rw [Equiv.apply_symm_apply] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hφ : φ u = Multiplicative.toAdd (Abelianization.lift ψ (Additive.toMul u)) •
        ((Complex.I : ℂ) : ℂ₂) := rfl
    rw [hφ, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq,
      AddSubgroup.mem_zmultiples_iff] at hk
    obtain ⟨j, hj⟩ := hk
    have him := congrArg Complex.im hj
    simp at him
    refine hu (Additive.toMul.injective (hinj ?_))
    rw [toMul_zero, map_one]
    exact Multiplicative.toAdd.injective (by exact_mod_cast him.symm)
  · obtain ⟨Θ⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_torusKnot 2 3 h x₀
    have hperm := (PresentedGroup.zpowRelatorHomEquiv 2 3 (Equiv.Perm (Fin 3))).apply_symm_apply
      ⟨(Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2), by decide⟩
    set perm : PresentedGroup {FreeGroup.zpowRelator 2 3} →* Equiv.Perm (Fin 3) :=
      (PresentedGroup.zpowRelatorHomEquiv 2 3 (Equiv.Perm (Fin 3))).symm
        ⟨(Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2), by decide⟩
    have hperm0 : perm (PresentedGroup.of 0) = Equiv.swap 0 1 := congrArg (fun g => g.1.1) hperm
    have hperm1 : perm (PresentedGroup.of 1) = Equiv.swap 0 1 * Equiv.swap 1 2 :=
      congrArg (fun g => g.1.2) hperm
    have hc : Θ.symm (PresentedGroup.of 0) * Θ.symm (PresentedGroup.of 1) *
        (Θ.symm (PresentedGroup.of 0))⁻¹ * (Θ.symm (PresentedGroup.of 1))⁻¹ ≠ 1 := by
      intro hc
      have h2 := congrArg (fun g => perm (Θ g)) hc
      simp only [map_mul, map_inv, map_one, MulEquiv.apply_symm_apply, hperm0, hperm1] at h2
      revert h2
      decide
    obtain ⟨γ, hγ⟩ : ∃ γ : Path x₀ x₀, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
        Θ.symm (PresentedGroup.of 0) * Θ.symm (PresentedGroup.of 1) *
          (Θ.symm (PresentedGroup.of 0))⁻¹ * (Θ.symm (PresentedGroup.of 1))⁻¹ := by
      generalize Θ.symm (PresentedGroup.of 0) * Θ.symm (PresentedGroup.of 1) *
        (Θ.symm (PresentedGroup.of 0))⁻¹ * (Θ.symm (PresentedGroup.of 1))⁻¹ = c
      induction c using Path.Homotopic.Quotient.ind with | mk γ =>
      exact ⟨γ, rfl⟩
    refine ⟨γ, ?_, by rw [hγ]; exact hc⟩
    have h3 : loopHom ((SolidTorusChecks.equivHom x₀).symm φ) x₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
      rw [hγ, map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm,
        mul_inv_cancel_right, mul_inv_cancel]
    exact ofAdd_eq_one.1 h3

end FirstCohomologyClass

end
