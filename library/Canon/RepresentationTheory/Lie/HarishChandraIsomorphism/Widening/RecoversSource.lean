import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism.Sanity

open LieAlgebra Module UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
namespace HarishChandraIsomorphism.Sanity
section General
variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]

/-- For `σ` the source's `ι` (an involution of `𝔤` that is `-1` on `𝔥₀ = H`), `τ` is the printed
antiautomorphism: `u ↦ τ(u)` read in `U(𝔤)` is an involution, so `τ` is bijective, and `τ` is the
identity on `𝔥₀`. Agrees with the source where `σ` meets the two printed clauses on `ι`; where
they fail the Lean still defines `τ = (principal antiautomorphism) ∘ U(σ)`, which the source does
not consider (see `twistedPrincipalAnti_not_involutive_rat`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, pp. 95–96,
unnumbered.
Catalogue: rt-con-antiautomorphism-u. -/
theorem twistedPrincipalAnti_of_involution (H : LieSubalgebra K L) (σ : L ≃ₗ⁅K⁆ L)
    (hinv : ∀ x, σ (σ x) = x) (hH : ∀ h ∈ H, σ h = -h) :
    Function.Involutive (fun u ↦ (twistedPrincipalAnti σ u).unop) ∧
      Function.Bijective (twistedPrincipalAnti σ) ∧
      ∀ h ∈ H, twistedPrincipalAnti σ (ι K h) = MulOpposite.op (ι K h) := by
  have hτ (x : L) : twistedPrincipalAnti σ (ι K x) = MulOpposite.op (-ι K (σ x)) := by
    rw [twistedPrincipalAnti, lift_ι_apply]
    rfl
  have hI : Function.Involutive (fun u ↦ (twistedPrincipalAnti σ u).unop) := by
    intro u
    induction u using uea_induction with
    | alg r =>
      simp only [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
    | hι x =>
      simp only [hτ, MulOpposite.unop_op, map_neg, MulOpposite.unop_neg, neg_neg, hinv]
    | mul a b ha hb =>
      simp only [map_mul, MulOpposite.unop_mul] at ha hb ⊢
      rw [ha, hb]
    | add a b ha hb =>
      simp only [map_add, MulOpposite.unop_add] at ha hb ⊢
      rw [ha, hb]
  refine ⟨hI, ?_, fun h hh ↦ by rw [hτ, hH h hh, map_neg, neg_neg]⟩
  have e : (twistedPrincipalAnti σ : UniversalEnvelopingAlgebra K L → _) =
      MulOpposite.op ∘ (fun u ↦ (twistedPrincipalAnti σ u).unop) := rfl
  rw [e]
  exact MulOpposite.opEquiv.bijective.comp hI.bijective

/-- On its own regime (a unique `u ∈ U(H)` with `x - u ∈ N·U(𝔤)`) the Harish-Chandra projection
is that `u`: the fallback `0` is never taken there. Agrees with the source where the unique `u`
exists (for `x ∈ Z(𝔤)`, `H` a Cartan subalgebra, `N = 𝔫`: the Poincaré–Birkhoff–Witt theorem,
which Mathlib lacks); where it fails see `harishChandraProjection_of_not_existsUnique`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §1, p. 19,
unnumbered (citing Bourbaki, Ch. VII, §6, no. 4).
Catalogue: rt-def-harish-chandra-isomorphism. -/
theorem harishChandraProjection_eq_iff (H : LieSubalgebra K L) (N : Submodule K L)
    (x : UniversalEnvelopingAlgebra K L)
    (hx : ∃! u : UniversalEnvelopingAlgebra K H,
      x - lift K ((ι K).comp H.incl) u ∈ N.map (ι K).toLinearMap * ⊤)
    (u : UniversalEnvelopingAlgebra K H) :
    H.harishChandraProjection N x = u ↔
      x - lift K ((ι K).comp H.incl) u ∈ N.map (ι K).toLinearMap * ⊤ := by
  rw [LieSubalgebra.harishChandraProjection, dif_pos hx]
  exact ⟨fun e ↦ e ▸ hx.exists.choose_spec, fun h ↦ hx.unique hx.exists.choose_spec h⟩

/-- Off its regime (no unique `u ∈ U(H)` with `x - u ∈ N·U(𝔤)`) the Harish-Chandra projection
is the fallback `0`, a value that the source does not give: the source projects only central
elements, for which the unique `u` exists.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §1, p. 19,
unnumbered (citing Bourbaki, Ch. VII, §6, no. 4).
Catalogue: rt-def-harish-chandra-isomorphism. -/
theorem harishChandraProjection_of_not_existsUnique (H : LieSubalgebra K L)
    (N : Submodule K L) (x : UniversalEnvelopingAlgebra K L)
    (hx : ¬ ∃! u : UniversalEnvelopingAlgebra K H,
      x - lift K ((ι K).comp H.incl) u ∈ N.map (ι K).toLinearMap * ⊤) :
    H.harishChandraProjection N x = 0 := by
  rw [LieSubalgebra.harishChandraProjection, dif_neg hx]

end General
end HarishChandraIsomorphism.Sanity

namespace HarishChandraIsomorphism.Sanity
section Rational

/-- Off the source's clause ⸤`ι` involutive⸥: on the abelian Lie algebra `ℚ` the Lie automorphism
`σ = 2` gives a `τ` that is not an involution (`τ(τ(1)) = 4`), so the Lean `τ` takes inputs that
the source's `ι` excludes, and there it is not the printed involutive antiautomorphism.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, pp. 95–96,
unnumbered.
Catalogue: rt-con-antiautomorphism-u. -/
theorem twistedPrincipalAnti_not_involutive_rat :
    ∃ σ : ℚ ≃ₗ⁅ℚ⁆ ℚ, ¬ Function.Involutive (fun u ↦ (twistedPrincipalAnti σ u).unop) := by
  let σ : ℚ ≃ₗ⁅ℚ⁆ ℚ :=
    { toFun := fun x ↦ 2 * x
      invFun := fun x ↦ x / 2
      map_add' := fun x y ↦ by ring
      map_smul' := fun t x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      map_lie' := fun {x y} ↦ by
        simp only [LieRing.of_associative_ring_bracket]
        ring
      left_inv := fun x ↦ by simp only; ring
      right_inv := fun x ↦ by simp only; ring }
  refine ⟨σ, fun hinv ↦ ?_⟩
  have hτ (x : ℚ) : twistedPrincipalAnti σ (ι ℚ x) = MulOpposite.op (-ι ℚ (σ x)) := by
    rw [twistedPrincipalAnti, lift_ι_apply]
    rfl
  have h := congrArg (lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)) (hinv (ι ℚ 1))
  simp only [hτ, MulOpposite.unop_op, map_neg, MulOpposite.unop_neg, neg_neg,
    lift_ι_apply] at h
  change 2 * (2 * (1 : ℚ)) = 1 at h
  norm_num at h

/-- Off the source's clause ⸤`ι|𝔥₀ = -1`⸥: on the abelian Lie algebra `ℚ` with `H = ⊤` and
`σ = id` (involutive, but not `-1` on `H`), `τ` is not the identity on `H`: `τ(1) = -1`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, pp. 95–96,
unnumbered.
Catalogue: rt-con-antiautomorphism-u. -/
theorem twistedPrincipalAnti_refl_ne_rat :
    twistedPrincipalAnti (LieEquiv.refl : ℚ ≃ₗ⁅ℚ⁆ ℚ) (ι ℚ (1 : ℚ)) ≠
      MulOpposite.op (ι ℚ (1 : ℚ)) := by
  intro h
  have h' := congrArg (fun w ↦ lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ) w.unop) h
  simp only [twistedPrincipalAnti_refl, MulOpposite.unop_op, map_neg, lift_ι_apply] at h'
  change -(1 : ℚ) = 1 at h'
  norm_num at h'

/-- Off the regime of the Harish-Chandra projection: on the Lie algebra `ℚ` with `H = 0` and
`N = 0`, no `u ∈ U(H)` has `ι(1) - u ∈ N·U(𝔤)`, and the projection of `ι(1)` is the fallback `0`,
which is not a projection of `ι(1)` at all; the source gives no value there (`H = 0` is not a
Cartan subalgebra of `ℚ`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §1, p. 19,
unnumbered (citing Bourbaki, Ch. VII, §6, no. 4).
Catalogue: rt-def-harish-chandra-isomorphism. -/
theorem harishChandraProjection_off_regime_rat :
    (⊥ : LieSubalgebra ℚ ℚ).harishChandraProjection ⊥ (ι ℚ (1 : ℚ)) = 0 ∧
      ι ℚ (1 : ℚ) - lift ℚ ((ι ℚ).comp (⊥ : LieSubalgebra ℚ ℚ).incl)
          ((⊥ : LieSubalgebra ℚ ℚ).harishChandraProjection ⊥ (ι ℚ (1 : ℚ))) ∉
        (⊥ : Submodule ℚ ℚ).map (ι ℚ).toLinearMap * ⊤ := by
  let j := lift ℚ ((ι ℚ).comp (⊥ : LieSubalgebra ℚ ℚ).incl)
  let ε₁ : UniversalEnvelopingAlgebra ℚ ℚ →ₐ[ℚ] ℚ := lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)
  let ε₀ : UniversalEnvelopingAlgebra ℚ ℚ →ₐ[ℚ] ℚ := lift ℚ (0 : ℚ →ₗ⁅ℚ⁆ ℚ)
  have hj : ε₁.comp j = ε₀.comp j := by
    ext ⟨y, hy⟩
    rw [LieSubalgebra.mem_bot] at hy
    subst hy
    simp [-ι_apply, ε₁, ε₀, j, lift_ι_apply]
  have hnone : ∀ u, ι ℚ (1 : ℚ) - j u ∉ (⊥ : Submodule ℚ ℚ).map (ι ℚ).toLinearMap * ⊤ := by
    intro u hu
    rw [Submodule.map_bot, Submodule.bot_mul, Submodule.mem_bot, sub_eq_zero] at hu
    have h1 : ε₁ (ι ℚ (1 : ℚ)) = ε₀ (ι ℚ (1 : ℚ)) := by
      rw [hu, ← AlgHom.comp_apply, hj, AlgHom.comp_apply]
    simp only [ε₁, ε₀, lift_ι_apply] at h1
    change (1 : ℚ) = 0 at h1
    exact one_ne_zero h1
  have h0 : (⊥ : LieSubalgebra ℚ ℚ).harishChandraProjection ⊥ (ι ℚ (1 : ℚ)) = 0 :=
    harishChandraProjection_of_not_existsUnique _ _ _ fun ⟨u, hu, _⟩ ↦ hnone u hu
  exact ⟨h0, hnone _⟩

end Rational
end HarishChandraIsomorphism.Sanity
