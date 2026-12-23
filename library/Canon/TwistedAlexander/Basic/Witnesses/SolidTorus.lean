/-
Twisted Alexander polynomials of the solid torus, and of the products of the circle with a
simply connected space in degree one.
-/
import Canon.TwistedAlexander.Basic
import Canon.TwistedAlexander.Basic.Witnesses.Group
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Lemmas.TwistedAlexander.ContractibleCover
import Canon.Lemmas.TwistedAlexander.LiftedResolution
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrderTransport

/-!
# The solid torus, and degree one on `S¹ × F`

The fundamental group of a product `S¹ × F` with `F` simply connected is infinite cyclic.  Let
`φ` be a non-trivial homomorphism of it to the integers and `α` a homomorphism to a group `G`.

* The twisted Alexander polynomials of degree one of `(S¹ × F, φ, α)` over a domain are the
  units (`TwistedAlexanderB.isModuleOrder_circle_prod_one_iff_isUnit`): the
  twisted Alexander module of degree one vanishes.
* So over `ℤ` every twisted Alexander polynomial of degree one has breadth `0`, while the
  divisibility of the restriction of `φ` to the kernel of a homomorphism to a finite group is
  positive.  No representative has breadth `|G| n + (1 + b) div φ_α`, whatever the numbers `n`
  and `b` are (`TwistedAlexanderB.not_exists_isMonic_breadth_circle_prod`).
* If `F` is contractible, as for the solid torus `S¹ × D²`, the twisted Alexander polynomials
  of the degrees at least two are the units too, for every representation
  (`TwistedAlexanderB.isModuleOrder_circle_prod_iff_isUnit_of_two_le`,
  `TwistedAlexanderB.isModuleOrder_solidTorus_iff_isUnit`).  For `S¹ × S²` this
  fails in degree two, where `t^d - 1` is a twisted Alexander polynomial.
-/

namespace TwistedAlexanderB

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

section SimplyConnectedFibre

variable {R : Type} [CommRing R] {F : Type} [TopologicalSpace F] [SimplyConnectedSpace F]
  {x₀ : Circle × F} (φ : FundamentalGroup (Circle × F) x₀ →* Multiplicative ℤ)

/-- **Degree one on `S¹ × F`.**  Let `F` be simply connected, `φ` a non-trivial homomorphism of
the fundamental group of `S¹ × F` to the integers and `α` a homomorphism of it to a group `G`.
Over a domain `R`, the twisted Alexander polynomials of degree one of `(S¹ × F, φ, α)`, for the
action on `R[G]` through `α`, are the units of `R[t^{±1}]`. -/
theorem isModuleOrder_circle_prod_one_iff_isUnit [IsDomain R] {G : Type} [Group G]
    (hφ : φ ≠ 1) (α : FundamentalGroup (Circle × F) x₀ →* G) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ ((Representation.leftRegular R G).comp α) 1 Δ ↔ IsUnit Δ := by
  obtain ⟨g, hgen⟩ :=
    AlgebraicTopology.exists_forall_mem_zpowers_fundamentalGroup_circle_prod F x₀
  have hφg : φ g ≠ 1 := fun h => hφ (MonoidHom.ext fun x => by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen x)
    rw [map_zpow, h, one_zpow, MonoidHom.one_apply])
  have e : TwistedAlexanderB.groupModule φ ((Representation.leftRegular R G).comp α) 1
      ≃ₗ[R[T;T⁻¹]] TwistedAlexanderB.module φ ((Representation.leftRegular R G).comp α) 1 :=
    (AlgebraicTopology.groupHomologyIsoUniversalCoverHomology R[T;T⁻¹]
      (Rep.of (coefficientRep φ ((Representation.leftRegular R G).comp α))) 1
      le_rfl).toLinearEquiv
  rw [← isGroupPolynomial_iff_isUnit_of_zpowers φ α g hgen hφg Δ]
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e.symm h,
    fun h => Module.IsOrderB.map_linearEquiv e h⟩

/-- **The degree formula fails on `S¹ × F`.**  Let `F` be simply connected, `φ` a non-trivial
homomorphism of the fundamental group of `S¹ × F` to the integers and `α` a homomorphism of it
to a finite group `G`.  Whatever `n` and `b` are, no twisted Alexander polynomial of degree one
of `(S¹ × F, φ, α)` over `ℤ` is monic of breadth `|G| n + (1 + b) div φ_α`: all of them have
breadth `0`, and the divisibility of the restriction of `φ` to the kernel of `α` is positive. -/
theorem not_exists_isMonic_breadth_circle_prod (hφ : φ ≠ 1) (G : Type) [Group G] [Finite G]
    (α : FundamentalGroup (Circle × F) x₀ →* G) (n : ℕ∞) (b : ℕ) :
    ¬ ∃ Δ : ℤ[T;T⁻¹],
      IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
        ((Nat.card G * n + ((1 + b) * (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) :
          WithBot ℕ∞) := by
  rintro ⟨Δ, hΔ, -, hb⟩
  have hu : IsUnit Δ := (isModuleOrder_circle_prod_one_iff_isUnit φ hφ α Δ).1 hΔ
  have h1 : Δ.breadth = 0 := by
    rw [breadth_eq_of_associated (associated_one_iff_isUnit.2 hu), ← T_zero]
    exact breadth_T 0
  have hpos : 0 < (1 + b) * (φ.comp α.ker.subtype).divisibility :=
    Nat.mul_pos (by omega) (MonoidHom.divisibility_comp_ker_subtype_pos hφ α)
  rw [h1, ← WithBot.coe_zero, WithBot.map_coe, WithBot.coe_inj] at hb
  have h3 : (((1 + b) * (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) = 0 :=
    (add_eq_zero.1 hb.symm).2
  exact hpos.ne' (by exact_mod_cast h3)

end SimplyConnectedFibre

section Contractible

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- For a group isomorphic to the infinite cyclic group, the orders of the homology of degree
`i ≥ 2` with coefficients in `V[t^{±1}]` are the units, for every `φ` and every
representation. -/
theorem isGroupPolynomial_iff_isUnit_of_mulEquiv_int {π : Type} [Group π]
    (f : π ≃* Multiplicative ℤ) (φ : π →* Multiplicative ℤ) (ρ : Representation R π V) (i : ℕ)
    (hi : 2 ≤ i) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ ↔ IsUnit Δ := by
  have hφ : (φ.comp f.symm.toMonoidHom).comp f.toMonoidHom = φ :=
    MonoidHom.ext fun g => congrArg φ (f.symm_apply_apply g)
  have h := isGroupPolynomial_congr ρ f (LinearEquiv.refl R V)
    (φ.comp f.symm.toMonoidHom) (ρ.comp f.symm.toMonoidHom)
    (fun g v => by
      change ρ g v = ρ (f.symm (f g)) v
      rw [f.symm_apply_apply]) i Δ
  rw [hφ] at h
  exact h.trans (isGroupPolynomial_int_iff_isUnit_of_two_le _ _ i hi Δ)

/-- **The degrees at least two on `S¹ × D` with `D` contractible.**  For every homomorphism `φ`
of the fundamental group of `S¹ × D` to the integers and every representation, the twisted
Alexander polynomials of degree `i ≥ 2` are the units: the space is covered by the contractible
space `ℝ × D`, and its fundamental group is infinite cyclic.  For the solid torus `S¹ × D²`
these are the statements (2) and (3) of Lemma 2.8 of Friedl and Vidussi, with `b₃ = 0`. -/
theorem isModuleOrder_circle_prod_iff_isUnit_of_two_le {D : Type}
    [TopologicalSpace D] [ContractibleSpace D] {x₀ : Circle × D}
    (φ : FundamentalGroup (Circle × D) x₀ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup (Circle × D) x₀) V) (i : ℕ) (hi : 2 ≤ i)
    (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ ρ i Δ ↔ IsUnit Δ := by
  obtain ⟨e₀, rfl⟩ : ∃ e₀ : ℝ × D, Prod.map Circle.exp id e₀ = x₀ :=
    Function.Surjective.prodMap Circle.exp_surjective Function.surjective_id x₀
  have := ContractibleSpace.prod ℝ D
  have e : TwistedAlexanderB.groupModule φ ρ i ≃ₗ[R[T;T⁻¹]]
      TwistedAlexanderB.module φ ρ i :=
    (AlgebraicTopology.groupHomologyIsoUniversalCoverHomologyOfContractible
      (Circle.isCoveringMap_exp.prodMap (IsCoveringMap.id (X := D))) e₀ rfl R[T;T⁻¹]
      (Rep.of (coefficientRep φ ρ)) i).toLinearEquiv
  obtain ⟨f⟩ := AlgebraicTopology.nonempty_fundamentalGroup_circle_prod_mulEquiv D
    (Prod.map Circle.exp id e₀)
  rw [← isGroupPolynomial_iff_isUnit_of_mulEquiv_int f φ ρ i hi Δ]
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e.symm h,
    fun h => Module.IsOrderB.map_linearEquiv e h⟩

end Contractible

/-! ### The solid torus `S¹ × D²` -/

/-- **The twisted Alexander polynomials of the solid torus.**  Let `φ` be a non-trivial
homomorphism of the fundamental group of the solid torus `S¹ × D²` to the integers and `α` a
homomorphism of it to a group `G`.  The twisted Alexander polynomials of `(S¹ × D², φ, α)` over
`ℤ` in every degree `i ≥ 1` are the units of `ℤ[t^{±1}]`: `Δ_i = 1`. -/
theorem isModuleOrder_solidTorus_iff_isUnit
    {x₀ : Circle × Metric.closedBall (0 : ℂ) 1}
    (φ : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →* Multiplicative ℤ)
    (hφ : φ ≠ 1) {G : Type} [Group G]
    (α : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →* G) (i : ℕ) (hi : 1 ≤ i)
    (Δ : ℤ[T;T⁻¹]) :
    IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) i Δ ↔ IsUnit Δ := by
  have h0 : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  rcases hi.eq_or_lt with rfl | hi
  · exact isModuleOrder_circle_prod_one_iff_isUnit φ hφ α Δ
  · exact isModuleOrder_circle_prod_iff_isUnit_of_two_le φ _ i hi Δ

end TwistedAlexanderB
