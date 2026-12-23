/-
Tests for the completion of a hyperbolic structure to a hyperbolic manifold.
-/
import Canon.Hyperbolic.Completion.Sanity
import Canon.Lemmas.Links2.CuspSurgery.Extension
import Canon.Lemmas.Links2.CuspSurgery.Holonomy
import Canon.Published2.HyperbolicDeformation.Completion

/-!
# Tests for the completion to a hyperbolic manifold

* The manifold that completes a structure is unique up to homeomorphism. A complete structure on `X`
  is completed by `X`, and the complement of a point of `H³` is completed by `H³`.
* If a structure is completed by a manifold, its holonomy lies in the group of this manifold, so
  that it acts without fixed points.
* Dehn surgery on a cusp, the quotient of `H³` by the translations by `a` and `b`: the deformed
  structure with parameter `w` is completed by a hyperbolic manifold exactly when `w (p a + q b) = 2
  π i` for coprime integers `p` and `q`, and then by an open solid torus, the quotient of `H³` by a
  loxodromic transformation.
-/

namespace Published2.HyperbolicDeformation.CompletionSanity

open _root_.Hyperbolic

section General

variable {X : Type*} [TopologicalSpace X] {E Γ : Type*} [TopologicalSpace E] [Group Γ]
  [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {P : DevelopingPair e}

/-- The map of a manifold into its completion is injective. -/
private theorem injective_of_isMetricCompletion {Z : Type*} {δ : Z → Z → ENNReal} {f : X → Z}
    (h : IsMetricCompletion P.hyperbolicEDist δ f) : Function.Injective f := by
  have := P.simplyConnectedSpace
  have : ConnectedSpace X :=
    (e.symm.surjective.comp Quotient.mk_surjective).connectedSpace
      P.isQuotientCoveringMap_proj.continuous
  exact P.manifoldStructure.injective_of_isMetricCompletion
    (P.isMetricCompletion_hyperbolicEDist_iff.1 h)

/-- A complete hyperbolic manifold is a complete metric space with the distance of its structure. -/
private theorem exists_emetricSpace {Z : Type*} [t : TopologicalSpace Z] (S : CompleteStructure Z) :
    ∃ m : EMetricSpace Z, m.toUniformSpace.toTopologicalSpace = t ∧ CompleteSpace Z ∧
      ∀ z w, edist z w = S.developingPair.hyperbolicEDist z w := by
  obtain ⟨m, hm, -, hc, hdist, -⟩ := S.exists_metricSpace_locally_isometric
  refine ⟨m.toEMetricSpace, hm, hc, fun z w => ?_⟩
  obtain ⟨p, rfl⟩ := S.proj_surjective z
  obtain ⟨q, rfl⟩ := S.proj_surjective w
  have : Nonempty S.Γ := ⟨1⟩
  rw [S.hyperbolicEDist_developingPair, edist_dist, hdist, ENNReal.ofReal_iInf,
    ← (Equiv.inv S.Γ).iInf_comp]
  refine iInf_congr fun γ => ?_
  rw [← edist_dist, ← γ.1.isometry.edist_eq]
  exact congrArg (fun r => edist r (γ.1 q)) (γ.1.apply_symm_apply p)

/-- A map onto a dense subset of a complete hyperbolic manifold that preserves the distances is a
metric completion. -/
private theorem isMetricCompletion_of_denseRange {X Z : Type*} [t : TopologicalSpace Z]
    {S : CompleteStructure Z} {d : X → X → ENNReal} {f : X → Z} (hf : DenseRange f)
    (hd : ∀ x y, S.developingPair.hyperbolicEDist (f x) (f y) = d x y) :
    IsMetricCompletion d S.developingPair.hyperbolicEDist f := by
  obtain ⟨m, hm, hc, hdist⟩ := exists_emetricSpace S
  subst hm
  exact ⟨m, hdist, hc, hf, hd⟩

/-- If a structure is completed by a manifold, the holonomy of each covering transformation belongs
to the group of this manifold. In particular it has no fixed point unless it is trivial. -/
theorem hol_eq_one_of_fixed {Z : Type*} [TopologicalSpace Z] (h : IsCompletedBy P Z) {γ : Γ}
    {p : Hyperbolic.UpperHalfSpace} (hp : P.hol γ p = p) : P.hol γ = 1 := by
  obtain ⟨S, f, hf, -⟩ := h
  exact S.free _ (P.hol_mem_of_forall_eq hf P.isLocalHomeomorph_dev.isOpenMap γ) p hp

/-- The completion is unique: if a structure is completed by `Z`, it is completed by the spaces
homeomorphic to `Z` and no others. -/
theorem isCompletedBy_iff_nonempty_homeomorph {Z Z' : Type*} [TopologicalSpace Z]
    [TopologicalSpace Z'] (h : IsCompletedBy P Z) : IsCompletedBy P Z' ↔ Nonempty (Z ≃ₜ Z') := by
  obtain ⟨S, f, hf, hd⟩ := h
  constructor
  · rintro ⟨S', f', -, hd'⟩
    obtain ⟨φ, ⟨hφ, -⟩, -⟩ := hd.existsUnique_equiv hd'
    obtain ⟨m, hm, -, hm'⟩ := exists_emetricSpace S
    obtain ⟨n, hn, -, hn'⟩ := exists_emetricSpace S'
    subst hm hn
    exact ⟨(⟨φ, fun z w => (hn' _ _).trans ((hφ z w).trans (hm' z w).symm)⟩ : Z ≃ᵢ Z').toHomeomorph⟩
  · rintro ⟨φ⟩
    obtain ⟨S', hS', hp, -⟩ := S.exists_of_homeomorph φ
    obtain ⟨m, hm, -, hm'⟩ := exists_emetricSpace S
    have hd0 := hd
    obtain ⟨n, hn, -, hdense, hdist⟩ := hd0
    refine ⟨S', φ ∘ f, fun p => (congrArg φ (hf p)).trans (hp _).symm,
      isMetricCompletion_of_denseRange (φ.surjective.denseRange.comp ?_ φ.continuous) fun x y => ?_⟩
    · obtain rfl : m = n :=
        EMetricSpace.ext (EDist.ext (funext₂ fun z w => (hm' z w).trans (hn z w).symm))
      subst hm
      exact hdense
    · rw [← hdist]
      obtain ⟨p, hpx⟩ := S.proj_surjective (f x)
      obtain ⟨q, hqy⟩ := S.proj_surjective (f y)
      rw [Function.comp_apply, Function.comp_apply, ← hpx, ← hqy, ← hp, ← hp,
        S'.hyperbolicEDist_developingPair, S.hyperbolicEDist_developingPair, hS']

/-- A complete structure on `X` is completed by the spaces homeomorphic to `X` and no others. -/
theorem isCompletedBy_developingPair_iff (S : CompleteStructure X) {Z : Type*}
    [TopologicalSpace Z] : IsCompletedBy S.developingPair Z ↔ Nonempty (X ≃ₜ Z) :=
  isCompletedBy_iff_nonempty_homeomorph ⟨S, id, fun _ => rfl,
    isMetricCompletion_of_denseRange denseRange_id fun _ _ => rfl⟩

end General

/-- Example. The complement of a point of `H³` is completed by `H³`. -/
theorem isCompletedBy_compl_singleton (p₀ : Hyperbolic.UpperHalfSpace) :
    IsCompletedBy (openSubsetPair {p₀}ᶜ isOpen_compl_singleton
      (Hyperbolic.UpperHalfSpace.simplyConnectedSpace_compl_singleton p₀))
      Hyperbolic.UpperHalfSpace := by
  obtain ⟨T⟩ := CompleteStructure.nonempty_upperHalfSpace
  have hT := T.Γ_eq_bot_of_simplyConnectedSpace
  refine ⟨T, T.proj ∘ Subtype.val, fun p => rfl, isMetricCompletion_of_denseRange
    (T.proj_surjective.denseRange.comp (dense_compl_singleton p₀).denseRange_val
      T.continuous_proj) fun x y => ?_⟩
  have hsub : Subsingleton T.Γ := by rw [hT]; infer_instance
  let _ : Unique T.Γ := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  rw [hyperbolicEDist_compl_singleton, Function.comp_apply, Function.comp_apply,
    T.hyperbolicEDist_developingPair]
  exact iInf_unique (f := fun γ : T.Γ => edist (x : Hyperbolic.UpperHalfSpace) (γ.1 y))

section Cusp

variable {a b : ℂ} (h : LinearIndependent ℝ ![a, b])
  (hΓ : ∀ γ ∈ (cuspModel a b h).Γ, ∃ c : ℂ, ∀ p : Hyperbolic.UpperHalfSpace,
    γ p = Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

/-- Example. Let `p` and `q` be coprime integers, with `u p + v q = 1`, and let `w (p a + q b) = 2 π
i`, so that the cusp of the quotient of `H³` by the translations by `a` and `b` gets the Dehn
surgery coefficient `(p, q)` in the deformation with parameter `w`. The deformed structure is
completed by an open solid torus, the quotient of `H³` by a loxodromic transformation. -/
theorem isCompletedBy_cuspDeformation {w : ℂ} {p q u v : ℤ} (huv : u * p + v * q = 1)
    (hw : w * (p * a + q * b) = 2 * Real.pi * Complex.I) :
    IsCompletedBy (DevelopingPair.cuspDeformation hΓ w) (MulAction.orbitRel.Quotient
      (Subgroup.zpowers (moebius (cuspHolMatrix w (u * b - v * a))))
      Hyperbolic.UpperHalfSpace) := by
  have hw0 : w ≠ 0 := left_ne_zero_of_mul (hw ▸ Complex.two_pi_I_ne_zero)
  have hexp : Complex.exp (w * (p * a + q * b)) = 1 := by rw [hw, Complex.exp_two_pi_mul_I]
  have hL := CuspFilling.re_mul_ne_zero h huv hw
  have hS := CuspFilling.mem_cuspModel_iff h huv
  refine ⟨CuspFilling.model w (u * b - v * a) hL, CuspFilling.map (cuspModel a b h) w _ hL,
    CuspFilling.map_proj hΓ hS hw0 hexp hL, isMetricCompletion_of_denseRange
      (CuspFilling.denseRange_map hΓ hS hw0 hexp hL) fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := (cuspModel a b h).proj_surjective x
  obtain ⟨y, rfl⟩ := (cuspModel a b h).proj_surjective y
  rw [CuspFilling.map_proj hΓ hS hw0 hexp hL, CuspFilling.map_proj hΓ hS hw0 hexp hL,
    CuspFilling.hyperbolicEDist_eq hΓ hS hw hL, CompleteStructure.hyperbolicEDist_developingPair]

/-- Value. The deformation of the cusp with parameter `w ≠ 0` is completed by a hyperbolic manifold
exactly when its Dehn surgery coefficient is a pair of coprime integers. For instance, for the
coefficient `(2, 0)` the completion is an orbifold and for `(1 / 2, 0)` it is a cone manifold. -/
theorem exists_isCompletedBy_cuspDeformation_iff {w : ℂ} (hw : w ≠ 0) :
    (∃ (Z : Type) (_ : TopologicalSpace Z), IsCompletedBy (DevelopingPair.cuspDeformation hΓ w) Z) ↔
      ∃ p q : ℤ, IsCoprime p q ∧ w * (p * a + q * b) = 2 * Real.pi * Complex.I := by
  constructor
  · rintro ⟨Z, _, hZ⟩
    have hfix := fun γ q => hol_eq_one_of_fixed hZ (γ := γ) (p := q)
    obtain ⟨S, f, hf, hd⟩ := hZ
    -- the translation by `2 π i / w` belongs to the group, because the developing map is periodic
    let p₀ := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
    have hper : cuspDev w (translation (2 * Real.pi * Complex.I / w) p₀) = cuspDev w p₀ :=
      (cuspDev_eq_cuspDev_iff hw).2 ⟨1, by rw [Int.cast_one, one_mul]⟩
    obtain ⟨γ, hγ, hp⟩ := (cuspModel a b h).proj_eq_proj_iff.1 (injective_of_isMetricCompletion hd
      ((hf _).trans ((congrArg S.proj hper).trans (hf p₀).symm)))
    obtain ⟨m, n, rfl⟩ := (mem_closure_pair_translation (w₁ := a) (w₂ := b)).1 hγ
    have hmn : (m * a + n * b : ℂ) = 2 * Real.pi * Complex.I / w := by
      simpa [p₀] using congrArg Hyperbolic.UpperHalfSpace.z hp
    -- otherwise a multiple of `2 π i / w` would give a rotation in the group of the completion
    have hd0 : 0 < Int.gcd m n := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h0
      refine div_ne_zero Complex.two_pi_I_ne_zero hw (by simpa using hmn.symm)
    obtain ⟨m', n', hco, hm, hn⟩ := Int.exists_gcd_one hd0
    have hmn' : w * (m' * a + n' * b) = 2 * Real.pi * Complex.I / Int.gcd m n := by
      have hd0' : ((Int.gcd m n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd0.ne'
      have hm' : (m : ℂ) = m' * (Int.gcd m n : ℕ) := by
        exact_mod_cast congrArg (Int.cast (R := ℂ)) hm
      have hn' : (n : ℂ) = n' * (Int.gcd m n : ℕ) := by
        exact_mod_cast congrArg (Int.cast (R := ℂ)) hn
      rw [eq_div_iff hd0', ← mul_div_cancel₀ (2 * Real.pi * Complex.I) hw, ← hmn, hm', hn']
      ring
    have hmem : translation (m' * a + n' * b) ∈ (cuspModel a b h).Γ :=
      mem_closure_pair_translation.2 ⟨m', n', rfl⟩
    have hhol := DevelopingPair.cuspDeformation_hol hΓ w ⟨_, hmem⟩ (translation_apply _)
    have h1 := hfix ⟨_, hmem⟩ (Hyperbolic.UpperHalfSpace.mk (-1 / w) 1 one_pos) (by
      rw [hhol]
      refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
      · have h2 := cuspHolMatrix_smul_z_add hw (m' * a + n' * b)
          (Hyperbolic.UpperHalfSpace.mk (-1 / w) 1 one_pos)
        rw [Hyperbolic.UpperHalfSpace.mk_z, neg_div, neg_add_cancel, mul_zero] at h2
        rw [Hyperbolic.UpperHalfSpace.mk_z, neg_div]
        exact eq_neg_of_add_eq_zero_left h2
      · refine (cuspHolMatrix_smul_t w _ _).trans ?_
        rw [hmn', Complex.norm_exp, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
        simp)
    rw [hhol] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (exp_eq_one_of_moebius_cuspHolMatrix_eq_one h1)
    rw [hmn', div_eq_iff (Nat.cast_ne_zero.2 hd0.ne')] at hk
    have h2 : (1 : ℂ) = k * (Int.gcd m n : ℕ) := by
      apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
      linear_combination hk
    have h3 : k * (Int.gcd m n : ℤ) = 1 := by exact_mod_cast h2.symm
    refine ⟨m, n, Int.isCoprime_iff_gcd_eq_one.2 ?_, by rw [hmn, mul_div_cancel₀ _ hw]⟩
    exact_mod_cast Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg _) h3
  · rintro ⟨p, q, ⟨u, v, huv⟩, hpq⟩
    exact ⟨_, _, isCompletedBy_cuspDeformation h hΓ huv hpq⟩

end Cusp

end Published2.HyperbolicDeformation.CompletionSanity
