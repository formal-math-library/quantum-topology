import Canon.RepresentationTheory.GeometricLanglands.Oper.Action.DoubleCover
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Tests for the double cover of the formal coordinates
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped LaurentSeries PowerSeries TensorProduct KaehlerDifferential Polynomial

universe u v

namespace ComplementaryLemmas.DoubleCoverTests

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B]
  {L : SquareRoot (ModuleCat.of B Ω[B⁄k])} {R : Type u} [CommRing R] [Algebra k R]

/-- The products of the values of the map `L → R⟦t⟧` generate the unit ideal: the map spans. -/
theorem eq_top_of_root_mul_root_mem (x : CoordinateCover L R) {I : Ideal R⟦X⟧}
    (h : ∀ l l', x.root l * x.root l' ∈ I) : I = ⊤ := by
  have h1 : ∀ τ : L.root ⊗[B] L.root, formPullback x.coord.1 (L.iso.hom τ) ∈ I := fun τ => by
    induction τ using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact I.zero_mem
    | tmul l l' => exact x.root_mul_root l l' ▸ h l l'
    | add a b ha hb =>
      rw [map_add, map_add]
      exact I.add_mem ha hb
  have h2 : ∀ b, PowerSeries.derivative R (x.coord.1 b) ∈ I := fun b => by
    have := h1 (L.iso.inv (KaehlerDifferential.D k B b))
    rw [← formPullback_D]
    convert this
    exact (ConcreteCategory.congr_hom L.iso.inv_hom_id _).symm
  have hJ : (⊤ : Ideal R) ≤ I.map (PowerSeries.constantCoeff (R := R)) := by
    rw [← x.coord.2, Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    refine (Ideal.mem_map_iff_of_surjective _ PowerSeries.constantCoeff_surj).2 ⟨_, h2 b, ?_⟩
    refine (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans ?_
    simp only [PowerSeries.coeff_derivative, Nat.cast_zero, zero_add, mul_one]
  obtain ⟨f, hf, hf1⟩ := (Ideal.mem_map_iff_of_surjective _ PowerSeries.constantCoeff_surj).1
    (hJ (Submodule.mem_top (x := (1 : R))))
  exact Ideal.eq_top_of_isUnit_mem _ hf (PowerSeries.isUnit_iff_constantCoeff.2 (hf1 ▸ isUnit_one))

/-- Series that agree on the products of the values of the map `L → R⟦t⟧` are equal. -/
theorem eq_of_forall_mul_eq (x : CoordinateCover L R) {f g : R⟦X⟧}
    (h : ∀ l l', f * (x.root l * x.root l') = g * (x.root l * x.root l')) : f = g := by
  have h1 := eq_top_of_root_mul_root_mem x (I := (Ideal.span {f - g}).annihilator) fun l l' => by
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
    linear_combination h l l'
  have h2 := (Submodule.mem_annihilator_span_singleton (f - g) (1 : R⟦X⟧)).1 (h1 ▸ Submodule.mem_top)
  rwa [one_smul, sub_eq_zero] at h2

/-- **The sheets**: two points over one formal coordinate differ by a unique series `u`, and
`u² = 1`. -/
theorem existsUnique_root_eq {x y : CoordinateCover L R} (h : x.coord = y.coord) :
    ∃! u : R⟦X⟧, ∀ l, y.root l = u * x.root l := by
  let I : Ideal R⟦X⟧ :=
    { carrier := {f | ∃ u, ∀ l, f * y.root l = u * x.root l}
      add_mem' := fun ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, fun l => by rw [add_mul, add_mul, hu, hv]⟩
      zero_mem' := ⟨0, fun l => by rw [zero_mul, zero_mul]⟩
      smul_mem' := fun c _ ⟨u, hu⟩ => ⟨c * u, fun l => by
        rw [smul_eq_mul, mul_assoc, mul_assoc, hu]⟩ }
  have hI : I = ⊤ := eq_top_of_root_mul_root_mem y fun l l' => ⟨y.root l * x.root l', fun m => by
    rw [mul_assoc, mul_assoc, y.root_mul_root, x.root_mul_root, h]⟩
  obtain ⟨u, hu⟩ : (1 : R⟦X⟧) ∈ I := hI ▸ Submodule.mem_top
  exact ⟨u, fun l => (one_mul _).symm.trans (hu l),
    fun v hv => eq_of_forall_mul_eq x fun l l' => by
      rw [← mul_assoc, ← mul_assoc, ← hv, ← hu, one_mul]⟩

theorem sq_eq_one_of_root_eq {x y : CoordinateCover L R} (h : x.coord = y.coord) {u : R⟦X⟧}
    (hu : ∀ l, y.root l = u * x.root l) : u ^ 2 = 1 :=
  eq_of_forall_mul_eq x fun l l' => by
    have h1 : y.root l * y.root l' = x.root l * x.root l' := by
      rw [y.root_mul_root, x.root_mul_root, h]
    rw [hu, hu] at h1
    linear_combination h1

theorem toCoordAut_injective : Function.Injective (PowerSeries.toCoordAut R) := fun φ ψ h =>
  Subtype.ext <| AlgEquiv.ext fun f => HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
    have h1 : ∀ χ : PowerSeries.contAut R,
        (PowerSeries.toCoordAut R χ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (HahnSeries.ofPowerSeries ℤ R f) =
          HahnSeries.ofPowerSeries ℤ R ((χ : R⟦X⟧ ≃ₐ[R] R⟦X⟧) f) :=
      fun χ => IsLocalization.lift_eq _ f
    exact (h1 φ).symm.trans (h ▸ h1 ψ)

/-- **A covering**: the kernel of `Aut₂ O → Aut O` acts simply transitively on the points over one
formal coordinate. -/
theorem existsUnique_smul_eq {x y : CoordinateCover L R} (h : x.coord = y.coord) :
    ∃! σ : PowerSeries.halfFormAut R, halfFormAutProj R σ = 1 ∧ σ • x = y := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_root_eq h
  have hu2 := sq_eq_one_of_root_eq h hu
  have hu3 : u * u = 1 := (sq u).symm.trans hu2
  let σ : PowerSeries.halfFormAut R := ⟨SemidirectProduct.inl ⟨u, u, hu3, hu3⟩, by
    change u ^ 2 = PowerSeries.derivative R PowerSeries.X
    rw [hu2, PowerSeries.derivative_X]⟩
  have h1 : halfFormAutProj R σ = 1 := map_one (PowerSeries.toCoordAut R)
  refine ⟨σ, ⟨h1, CoordinateCover.ext ?_ (AddMonoidHom.ext fun l => (hu l).symm)⟩, ?_⟩
  · exact ((congrArg (coordAutSMul k B R · x.coord) h1).trans (coordAutSMul_one _)).trans h
  · rintro τ ⟨hτ, hx⟩
    have hr : τ.1.right = 1 := toCoordAut_injective (hτ.trans (map_one _).symm)
    refine Subtype.ext (SemidirectProduct.ext (Units.ext (huniq _ fun l => ?_)) hr)
    have h2 : (τ.1.left : R⟦X⟧) * (τ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) (x.root l) = y.root l :=
      congrArg (fun z : CoordinateCover L R => z.root l) hx
    rw [hr] at h2
    exact h2.symm

/-- The other point over the same formal coordinate: the isomorphism `α^* L ≅ R⟦t⟧ (dt)^{1/2}` with
the opposite sign. -/
def opposite (x : CoordinateCover L R) : CoordinateCover L R where
  coord := x.coord
  root := -x.root
  root_smul b l := by rw [AddMonoidHom.neg_apply, x.root_smul, AddMonoidHom.neg_apply, mul_neg]
  root_mul_root l l' := by
    rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, neg_mul_neg, x.root_mul_root]

/-- **Two sheets**: over a domain in which `2 ≠ 0` there are two points over a formal coordinate as
soon as there is one. -/
theorem ncard_coord_eq [IsDomain R] (h2 : (2 : R) ≠ 0) (x : CoordinateCover L R) :
    {y : CoordinateCover L R | y.coord = x.coord}.ncard = 2 := by
  have h1 : (1 : R⟦X⟧) ≠ -1 := fun h => h2 <| by
    have := congrArg (PowerSeries.constantCoeff (R := R)) h
    rw [map_neg, map_one, eq_neg_iff_add_eq_zero, one_add_one_eq_two] at this
    exact this
  have hne : x ≠ opposite x := fun h => h1 <| eq_of_forall_mul_eq x fun l l' => by
    have : x.root l = -x.root l := congrArg (fun z : CoordinateCover L R => z.root l) h
    rw [neg_one_mul, one_mul, ← neg_mul, ← this]
  rw [Set.ncard_eq_two]
  refine ⟨x, opposite x, hne, Set.ext fun y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_root_eq (Eq.symm h)
    obtain rfl | rfl :=
      mul_self_eq_one_iff.1 ((sq u).symm.trans (sq_eq_one_of_root_eq (Eq.symm h) hu))
    · exact .inl (CoordinateCover.ext h (AddMonoidHom.ext fun l => (hu l).trans (one_mul _)))
    · exact .inr (CoordinateCover.ext h (AddMonoidHom.ext fun l => (hu l).trans (neg_one_mul _)))
  · rintro (rfl | rfl) <;> rfl

/-! ### The affine line -/

variable (k) in
/-- The square root `k[x] (dx)^{1/2}` of the differentials of the affine line. -/
def lineRoot : SquareRoot (ModuleCat.of k[X] Ω[k[X]⁄k]) :=
  SquareRoot.unit.ofIso (KaehlerDifferential.polynomialEquiv k).symm.toModuleIso

theorem lineRoot_iso_tmul (p q : k[X]) : (lineRoot k).iso.hom (p ⊗ₜ[k[X]] q) =
    (p * q) • KaehlerDifferential.D k k[X] Polynomial.X :=
  rfl

/-- The point of the double cover over `α` given by a square root `g` of the derivative of the
parameter: it sends `(dx)^{1/2}` to `g (dt)^{1/2}`. -/
def linePoint (α : formalCoordinates k k[X] R) (g : R⟦X⟧)
    (h : g ^ 2 = PowerSeries.derivative R (α.1 Polynomial.X)) : CoordinateCover (lineRoot k) R where
  coord := α
  root := (AddMonoidHom.mulRight g).comp (α.1 : k[X] →+ R⟦X⟧)
  root_smul (b l : k[X]) := by
    change α.1 (b * l) * g = α.1 b * (α.1 l * g)
    rw [map_mul, mul_assoc]
  root_mul_root (l l' : k[X]) := by
    rw [lineRoot_iso_tmul, formPullback_smul, formPullback_D, ← h]
    change α.1 l * g * (α.1 l' * g) = _
    rw [map_mul]
    ring

/-- **The double cover of the affine line**: the points over a formal coordinate `x = f(t)` are the
square roots of the derivative `f'`. -/
theorem exists_coord_eq_iff (α : formalCoordinates k k[X] R) :
    (∃ x : CoordinateCover (lineRoot k) R, x.coord = α) ↔
      ∃ g : R⟦X⟧, g ^ 2 = PowerSeries.derivative R (α.1 Polynomial.X) := by
  refine ⟨fun ⟨x, h⟩ => ⟨x.root (1 : k[X]), ?_⟩, fun ⟨g, h⟩ => ⟨linePoint α g h, rfl⟩⟩
  refine (sq _).trans ((x.root_mul_root _ _).trans ?_)
  rw [lineRoot_iso_tmul, formPullback_smul, formPullback_D, h, mul_one, map_one, one_mul]

/-- The formal coordinate `x = c t` at the origin of the affine line, for a unit `c`. -/
def scaledCoordinate (c : Rˣ) : formalCoordinates k k[X] R :=
  ⟨Polynomial.aeval (PowerSeries.C (c : R) * PowerSeries.X), Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span ⟨Polynomial.X, by simp⟩) c.isUnit⟩

/-- There is a point over `x = c t` exactly when `c` is a square. -/
theorem exists_coord_eq_scaledCoordinate_iff (c : Rˣ) :
    (∃ x : CoordinateCover (lineRoot k) R, x.coord = scaledCoordinate c) ↔ IsSquare (c : R) := by
  have h : PowerSeries.derivative R ((scaledCoordinate (k := k) c).1 Polynomial.X) =
      PowerSeries.C (c : R) := by
    change PowerSeries.derivative R (Polynomial.aeval _ Polynomial.X) = _
    rw [Polynomial.aeval_X, Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_C,
      smul_zero, add_zero, smul_eq_mul, mul_one]
  rw [exists_coord_eq_iff, h]
  refine ⟨fun ⟨g, hg⟩ => ⟨PowerSeries.constantCoeff g, ?_⟩, fun ⟨r, hr⟩ => ⟨PowerSeries.C r, ?_⟩⟩
  · rw [← map_mul, ← sq, hg, PowerSeries.constantCoeff_C]
  · rw [← map_pow, sq, ← hr]

/-- Over `ℚ` there is no point over `x = 2 t`, while over `ℝ` there is one. -/
theorem isEmpty_two_and_nonempty_two :
    (¬ ∃ x : CoordinateCover (lineRoot ℚ) ℚ, x.coord = scaledCoordinate (.mk0 2 two_ne_zero)) ∧
      ∃ x : CoordinateCover (lineRoot ℚ) ℝ, x.coord = scaledCoordinate (.mk0 2 two_ne_zero) := by
  rw [exists_coord_eq_scaledCoordinate_iff, exists_coord_eq_scaledCoordinate_iff]
  refine ⟨?_, Real.sqrt 2, (Real.mul_self_sqrt zero_le_two).symm⟩
  rintro ⟨r, hr⟩
  exact irrational_sqrt_two ⟨|r|, by
    rw [Rat.cast_abs, ← Real.sqrt_mul_self_eq_abs, ← Rat.cast_mul, ← hr]
    norm_num⟩

/-- **Two points of the double cover over one formal coordinate**, on the affine line over `ℚ`. -/
theorem exists_ne_coord_eq : ∃ (L : SquareRoot (ModuleCat.of ℚ[X] Ω[ℚ[X]⁄ℚ]))
    (x y : CoordinateCover L ℚ), x.coord = y.coord ∧ x ≠ y := by
  obtain ⟨x, hx⟩ := (exists_coord_eq_scaledCoordinate_iff (k := ℚ) (1 : ℚˣ)).2 ⟨1, (one_mul _).symm⟩
  obtain ⟨y, z, hyz, h⟩ := Set.ncard_eq_two.1 (ncard_coord_eq two_ne_zero x)
  have hy : y ∈ {y : CoordinateCover (lineRoot ℚ) ℚ | y.coord = x.coord} := h ▸ .inl rfl
  have hz : z ∈ {y : CoordinateCover (lineRoot ℚ) ℚ | y.coord = x.coord} := h ▸ .inr rfl
  exact ⟨_, y, z, Eq.trans hy (Eq.symm hz), hyz⟩

/-! ### The double cover of the bundles -/

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (A : CoordinateLoopAction.{u, v} k B H R)

theorem doubleCover_smul (s : LoopGroup k H R ⋊[(loopAut k H R).comp (halfFormAutProj R)]
    PowerSeries.halfFormAut R) (q : A.doubleCover L) :
    (s • q).1 = ((⟨s.left, halfFormAutProj R s.right⟩ : LoopGroup k H R ⋊[loopAut k H R] _) • q.1.1,
      s.right • q.1.2) :=
  rfl

/-- A loop acts on the component in `M^` alone. -/
theorem doubleCover_smul_inl (g : LoopGroup k H R) (q : A.doubleCover L) :
    ((SemidirectProduct.inl g :
      LoopGroup k H R ⋊[(loopAut k H R).comp (halfFormAutProj R)] PowerSeries.halfFormAut R) •
        q).1 = ((SemidirectProduct.inl g : LoopGroup k H R ⋊[loopAut k H R] _) • q.1.1, q.1.2) := by
  rw [doubleCover_smul]
  exact Prod.ext (congrArg (fun φ => (⟨g, φ⟩ : LoopGroup k H R ⋊[loopAut k H R] _) • q.1.1)
    (map_one _)) (one_smul (PowerSeries.halfFormAut R) q.1.2)

/-- **A covering**: the kernel of `Aut₂ O → Aut O` acts simply transitively on the points of `M₂^`
over one point of `M^`. -/
theorem existsUnique_inr_smul_eq {q q' : A.doubleCover L} (h : q.1.1 = q'.1.1) :
    ∃! σ : PowerSeries.halfFormAut R, halfFormAutProj R σ = 1 ∧ (SemidirectProduct.inr σ :
      LoopGroup k H R ⋊[(loopAut k H R).comp (halfFormAutProj R)] _) • q = q' := by
  obtain ⟨σ, ⟨hσ, hx⟩, hu⟩ :=
    existsUnique_smul_eq (q.2.symm.trans ((congrArg A.coord h).trans q'.2))
  have key : ∀ τ : PowerSeries.halfFormAut R, halfFormAutProj R τ = 1 →
      ((SemidirectProduct.inr τ :
        LoopGroup k H R ⋊[(loopAut k H R).comp (halfFormAutProj R)] _) • q).1 =
          (q.1.1, τ • q.1.2) := fun τ hτ =>
    (doubleCover_smul A _ q).trans (Prod.ext ((congrArg
      (fun φ => (⟨1, φ⟩ : LoopGroup k H R ⋊[loopAut k H R] _) • q.1.1) hτ).trans
        (one_smul (LoopGroup k H R ⋊[loopAut k H R] _) q.1.1)) rfl)
  refine ⟨σ, ⟨hσ, Subtype.ext ((key σ hσ).trans (Prod.ext h hx))⟩, fun τ ⟨hτ, hq⟩ => ?_⟩
  exact hu τ ⟨hτ, congrArg Prod.snd ((key τ hτ).symm.trans (congrArg Subtype.val hq))⟩

end ComplementaryLemmas.DoubleCoverTests

end
