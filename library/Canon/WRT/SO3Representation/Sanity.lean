/-
Tests and examples for the SO(3) quantum representation.
-/
import Canon.WRT.SO3Representation
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.WRT.SignedSpace
import Canon.Lemmas.WRT.SO3TorusDiffeomorphisms
import Canon.WRT.QuantumRepresentation.MappingCylinder.Sanity

/-!
# Tests for `WRT.IsSO3Representation`

* The index is odd and at least three, and `A` has the order `r` or `2r`
  (`odd_three_le_orderOf`); at `A = 1` nothing is a representation (`not_at_one`).
* There is at most one representation (`eq_of_isSO3Representation`).
* The colour two is enough: two parallel copies of each curve are carried to two parallel copies of
  its image (`carriesColouredCurves_iff_sq`).
* The link with mapping cylinders: at order `2r` the representation
  `FurtherNotions.IsBHMVRepresentation`, by the operators of mapping cylinders, is this one wherever the
  coloured curves generate all endomorphisms (`isSO3Representation_of_isBHMVRepresentation`), so on
  the torus (`torus_of_isBHMVRepresentation`).  For every splitting the two are the same by the
  theorem `WRT.isSO3Representation_iff_isBHMVRepresentation`.
* The representations at `A` and `-A` correspond (`exists_isSO3Representation_neg`).
* At the index three the spaces are lines, and the trivial homomorphism is the representation of
  every splitting (`isSO3Representation_three_one`).
* The torus: for every odd `r ≥ 3` and every `A` of order `r` or `2r` there is exactly one
  representation (`exists_torus`, `existsUnique_torus`).  In the basis of the colours
  `0, 2, …, r - 3` it has the matrices of the source, `A^(-j (j + 2))` for a Dehn twist and
  `[(i + 1) (j + 1)]` for the exchange of the factors (`torus_values`); from the index five on it is
  not trivial (`not_torus_one`).
-/

namespace WRT.SO3RepresentationSanity

open scoped Manifold ContDiff
open Polynomial Skein Set Function SO3Torus

noncomputable section

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g} {r : ℕ} {A : ℂˣ}
  {ρ ρ' : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
    Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}

/-- The index `r` is odd and at least three, and the parameter `A` has the order `r` or `2r`. -/
theorem odd_three_le_orderOf (h : IsSO3Representation s r A ρ) :
    Odd r ∧ 3 ≤ r ∧ (orderOf A = r ∨ orderOf A = 2 * r) := by
  obtain ⟨hr, h3, hA, -⟩ := h
  refine ⟨hr, h3, ?_⟩
  have h1 := hA.eq_orderOf.symm
  rw [orderOf_pow' A two_ne_zero] at h1
  rcases Nat.even_or_odd (orderOf A) with he | ho
  · rw [Nat.gcd_eq_right he.two_dvd] at h1
    exact Or.inr (by rw [← h1, Nat.mul_div_cancel' he.two_dvd])
  · rw [Nat.coprime_two_right.2 ho, Nat.div_one] at h1
    exact Or.inl h1

/-- Outside the theory, at `A = 1`, nothing is a representation. -/
theorem not_at_one (ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ 1 ≃ₗ[ℂ] BHMVSpace s ℂ 1) ⧸
    Subgroup.center (BHMVSpace s ℂ 1 ≃ₗ[ℂ] BHMVSpace s ℂ 1)) : ¬ IsSO3Representation s r 1 ρ :=
  fun h => by
    have h' := odd_three_le_orderOf h
    rw [orderOf_one] at h'
    omega

/-- **There is at most one `SO(3)` representation.** -/
theorem eq_of_isSO3Representation (h : IsSO3Representation s r A ρ)
    (h' : IsSO3Representation s r A ρ') : ρ = ρ' := by
  refine MonoidHom.ext fun φ => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
  rw [← hT]
  exact (h'.2.2.2 f T).2 ((h.2.2.2 f T).1 hT)

/-- The Chebyshev polynomials of even index are polynomials in the square. -/
private theorem exists_comp_sq (n : ℕ) :
    ∃ P : ℂ[X], Chebyshev.S ℂ ((2 * n : ℕ) : ℤ) = P.comp (X ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨1, by simp⟩
    | 1 => exact ⟨X - 1, by simp [Chebyshev.S_two]⟩
    | n + 2 =>
      obtain ⟨P, hP⟩ := ih (n + 1) (by omega)
      obtain ⟨Q, hQ⟩ := ih n (by omega)
      refine ⟨(X - 2) * P - Q, ?_⟩
      have h1 := Chebyshev.S_add_two ℂ ((2 * n + 2 : ℕ) : ℤ)
      have h2 := Chebyshev.S_add_two ℂ ((2 * n + 1 : ℕ) : ℤ)
      have h3 := Chebyshev.S_add_two ℂ ((2 * n : ℕ) : ℤ)
      push_cast at h1 h2 h3 hP hQ ⊢
      have e1 : (2 * ((n : ℤ) + 2)) = 2 * n + 2 + 2 := by ring
      have e2 : (2 * ((n : ℤ) + 1)) = 2 * n + 2 := by ring
      rw [e2] at hP
      rw [e1, h1, sub_comp, mul_comp, sub_comp, X_comp, ofNat_comp, ← hP, ← hQ]
      have e3 : (2 * (n : ℤ) + 2 + 1) = 2 * n + 1 + 2 := by ring
      have e4 : (2 * (n : ℤ) + 1 + 1) = 2 * n + 2 := by ring
      rw [e3, h2, e4]
      linear_combination h3

/-- **The colour two is enough.**  An automorphism carries coloured curves as `f` does exactly when
it carries the square of the operator of every simple closed curve `γ`, the operator of two parallel
copies of `γ`, to the square of the operator of `f(γ)`. -/
theorem carriesColouredCurves_iff_sq {f : F ≃ₜ F} {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A} :
    CarriesColouredCurves s A f T ↔ ∀ γ : Set F, Surface.IsSimpleClosedCurve γ →
      T.conj (skeinOperator s ℂ A (curveClass oF ℂ A γ) ^ 2) =
        skeinOperator s ℂ A (curveClass oF ℂ A (f '' γ)) ^ 2 := by
  refine forall₂_congr fun γ _ => ⟨fun h => ?_, fun h n hn => ?_⟩
  · have h2 := h 2 even_two
    rw [conj_aeval, Nat.cast_ofNat, Chebyshev.S_two, map_sub, map_sub, map_one, map_one, map_pow,
      map_pow, aeval_X, aeval_X, sub_left_inj] at h2
    rw [← h2]
    exact map_pow (T.conjAlgEquiv ℂ) _ 2
  · obtain ⟨k, rfl⟩ := hn.two_dvd
    obtain ⟨P, hP⟩ := exists_comp_sq k
    rw [hP, aeval_comp, aeval_comp, map_pow, aeval_X, map_pow, aeval_X, conj_aeval, h]

/-- **Links.**  An automorphism that carries the operator of every framed link of `F × ℝ` to the
operator of its image carries coloured curves. -/
theorem carriesColouredCurves_of_comp {f : Surface.diffeoGroup oF (∅ : Set F)}
    {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A}
    (h : ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
        T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
          skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ T.toLinearMap) :
    CarriesColouredCurves s A f T := by
  have := s.finrank_and_boundaryless.2
  intro γ _ n _
  rw [conj_aeval]
  congr 1
  rw [curveClass_of_boundaryless, curveClass_of_boundaryless, LinearEquiv.conj_apply,
    h _ _ (coe_ofSet_image f γ), LinearMap.comp_assoc, LinearEquiv.comp_coe,
    LinearEquiv.symm_trans_self]
  rfl

/-- An automorphism that carries all curves carries coloured curves. -/
theorem carriesColouredCurves_of_carriesCurves {f : F ≃ₜ F}
    {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A} (h : CarriesCurves s A f T) :
    CarriesColouredCurves s A f T := fun γ _ n _ => by rw [conj_aeval, h]

/-- Two automorphisms have the same class exactly when they conjugate all endomorphisms alike. -/
private theorem mk_eq_mk_iff_conj {V : Type*} [AddCommGroup V] [Module ℂ V] {T T' : V ≃ₗ[ℂ] V} :
    (QuotientGroup.mk T : (V ≃ₗ[ℂ] V) ⧸ Subgroup.center (V ≃ₗ[ℂ] V)) = QuotientGroup.mk T' ↔
      T.conjAlgEquiv ℂ = T'.conjAlgEquiv ℂ := by
  rw [QuotientGroup.eq, LinearEquiv.mem_center_iff, ← LinearEquiv.conjAlgAut_eq_one_iff, map_mul,
    map_inv, inv_mul_eq_one]
  exact ⟨fun h => AlgEquiv.ext fun x => DFunLike.congr_fun h x,
    fun h => AlgEquiv.ext fun x => DFunLike.congr_fun h x⟩

/-- The operators of the simple closed curves with even colours. -/
def evenOperators (s : HeegaardSplitting oF g) (A : ℂˣ) : Set (Module.End ℂ (BHMVSpace s ℂ A)) :=
  {x | ∃ γ, Surface.IsSimpleClosedCurve γ ∧ ∃ n : ℕ, Even n ∧
    x = aeval (skeinOperator s ℂ A (curveClass oF ℂ A γ)) (Chebyshev.S ℂ n)}

/-- Where the coloured curves generate all endomorphisms, the automorphisms that carry them as `f`
does differ by scalars. -/
theorem mk_eq_mk_of_adjoin_eq_top (hgen : Algebra.adjoin ℂ (evenOperators s A) = ⊤)
    {f : F ≃ₜ F} {T T' : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A}
    (h : CarriesColouredCurves s A f T) (h' : CarriesColouredCurves s A f T') :
    (QuotientGroup.mk T : (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)) = QuotientGroup.mk T' := by
  rw [mk_eq_mk_iff_conj]
  refine AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top hgen ?_)
  rintro _ ⟨γ, hγ, n, hn, rfl⟩
  exact (h γ hγ n hn).trans (h' γ hγ n hn).symm

/-- **Where the coloured curves generate all endomorphisms**, a homomorphism is the `SO(3)`
representation as soon as its lifts carry coloured curves. -/
theorem iff_of_adjoin_eq_top (hgen : Algebra.adjoin ℂ (evenOperators s A) = ⊤) (hr : Odd r)
    (h3 : 3 ≤ r) (hA : IsPrimitiveRoot (A ^ 2) r) :
    IsSO3Representation s r A ρ ↔ ∀ (f : Surface.diffeoGroup oF (∅ : Set F))
      (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A), QuotientGroup.mk T = ρ (QuotientGroup.mk f) →
        CarriesColouredCurves s A f T := by
  refine ⟨fun h f T => (h.2.2.2 f T).1, fun h => ⟨hr, h3, hA, fun f T => ⟨h f T, fun hT => ?_⟩⟩⟩
  obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
  rw [← hU]
  exact mk_eq_mk_of_adjoin_eq_top hgen hT (h f U hU)

/-- **The link with mapping cylinders.**  Let `A` have the order `2r`.  Where the coloured curves
generate all endomorphisms, the representation by the operators of mapping cylinders is the `SO(3)`
representation. -/
theorem isSO3Representation_of_isBHMVRepresentation
    (hgen : Algebra.adjoin ℂ (evenOperators s A) = ⊤)
    (h : FurtherNotions.IsBHMVRepresentation s r A ρ) : IsSO3Representation s r A ρ := by
  have h3 := (FurtherNotions.MappingCylinderSanity.three_le_and_orderOf h).1
  exact (iff_of_adjoin_eq_top hgen h.1 h3 (h.2.1.pow (by omega) rfl)).2 fun f T hT =>
    carriesColouredCurves_of_comp fun L L' hL =>
      FurtherNotions.MappingCylinderSanity.comp_skeinOperator h hT hL

/-- **The criterion for existence.**  If each diffeomorphism has an automorphism that carries
coloured curves as it does, unique up to a scalar, then there is exactly one `SO(3)`
representation. -/
theorem existsUnique_of_forall_exists (hr : Odd r) (h3 : 3 ≤ r) (hA : IsPrimitiveRoot (A ^ 2) r)
    (hex : ∀ f : Surface.diffeoGroup oF (∅ : Set F), ∃ T, CarriesColouredCurves s A f T)
    (huniq : ∀ (f : Surface.diffeoGroup oF (∅ : Set F)) T T', CarriesColouredCurves s A f T →
      CarriesColouredCurves s A f T' → (QuotientGroup.mk T : (BHMVSpace s ℂ A ≃ₗ[ℂ]
        BHMVSpace s ℂ A) ⧸ Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)) =
          QuotientGroup.mk T') :
    ∃! ρ, IsSO3Representation s r A ρ := by
  have := s.finrank_and_boundaryless.2
  choose T hT using hex
  let φ : Surface.diffeoGroup oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) :=
    MonoidHom.mk' (fun f => QuotientGroup.mk (T f)) fun f f' =>
      huniq _ _ (T f * T f') (hT _) fun γ hγ n hn => by
        have h := hT f _ (hγ.image (f' : F ≃ₜ F).isEmbedding) n hn
        rw [← hT f' _ hγ n hn, ← image_comp] at h
        exact h
  have h1 : ∀ f ∈ Surface.smoothIsotopicToOne oF (∅ : Set F), φ f = 1 := fun f hf =>
    huniq f _ 1 (hT f) fun γ _ n _ => by
      rw [curveClass_image_eq (f := f) (f' := 1)
        (Surface.Mod.mk_eq_mk_iff.2 (Surface.mem_smoothIsotopicToOne.1 hf)),
        show (((1 : Surface.diffeoGroup oF (∅ : Set F)) : F ≃ₜ F) '' γ) = γ from image_id γ]
      rfl
  have hρ : IsSO3Representation s r A (QuotientGroup.lift _ φ h1) := by
    refine ⟨hr, h3, hA, fun f U => ⟨fun hU => ?_, fun hU => huniq f _ _ hU (hT f)⟩⟩
    intro γ hγ n hn
    rw [← hT f γ hγ n hn]
    exact DFunLike.congr_fun (mk_eq_mk_iff_conj.1 hU) _
  exact ⟨_, hρ, fun ρ' h' => eq_of_isSO3Representation h' hρ⟩

/-- Operators that correspond up to a sign correspond when they are coloured by an even number. -/
private theorem conj_aeval_S {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (σ : V ≃ₗ[ℂ] W) {x : Module.End ℂ V} {y : Module.End ℂ W} {u : ℤˣ}
    (h : σ.conj x = ((u : ℤ) : ℂ) • y) {n : ℕ} (hn : Even n) :
    σ.conj (aeval x (Chebyshev.S ℂ n)) = aeval y (Chebyshev.S ℂ n) := by
  obtain ⟨k, rfl⟩ := hn.two_dvd
  obtain ⟨P, hP⟩ := exists_comp_sq k
  have h' : σ.conjAlgEquiv ℂ x = ((u : ℤ) : ℂ) • y := h
  have hu : ((u : ℤ) : ℂ) ^ 2 = 1 := by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
  change σ.conjAlgEquiv ℂ _ = _
  rw [← AlgEquiv.coe_toAlgHom, ← aeval_algHom_apply, AlgEquiv.coe_toAlgHom, h', hP, aeval_comp,
    aeval_comp, map_pow, aeval_X, map_pow, aeval_X, _root_.smul_pow, hu, one_smul]

/-- The spaces at `A` and at `-A` are isomorphic: the vectors of links correspond up to signs, and
the operators of curves with even colours correspond. -/
theorem exists_linearEquiv_neg (s : HeegaardSplitting oF g) (A : ℂˣ) :
    ∃ σ : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ (-A),
      (∀ L, ∃ u : ℤˣ, σ (BHMVSpace.ofLink s ℂ A L) =
        ((u : ℤ) : ℂ) • BHMVSpace.ofLink s ℂ (-A) L) ∧
      ∀ (γ : Set F) (n : ℕ), Even n →
        σ.conj (aeval (skeinOperator s ℂ A (curveClass oF ℂ A γ)) (Chebyshev.S ℂ n)) =
          aeval (skeinOperator s ℂ (-A) (curveClass oF ℂ (-A) γ)) (Chebyshev.S ℂ n) := by
  have := s.finrank_and_boundaryless.2
  obtain ⟨σ, ε₀, ε, hσ, hε⟩ := s.exists_linearEquiv_neg ℂ A
  refine ⟨σ, fun L => ⟨ε₀ L, hσ L⟩, fun γ n hn => ?_⟩
  rw [curveClass_of_boundaryless, curveClass_of_boundaryless]
  exact conj_aeval_S σ (hε _) hn

/-- The isomorphism takes the automorphisms that carry coloured curves at `A` to those that do so at
`-A`. -/
private theorem carriesColouredCurves_neg_iff {σ : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ (-A)}
    (hσ : ∀ (γ : Set F) (n : ℕ), Even n →
      σ.conj (aeval (skeinOperator s ℂ A (curveClass oF ℂ A γ)) (Chebyshev.S ℂ n)) =
        aeval (skeinOperator s ℂ (-A) (curveClass oF ℂ (-A) γ)) (Chebyshev.S ℂ n))
    {f : F ≃ₜ F} {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A} :
    CarriesColouredCurves s (-A) f (σ.symm ≪≫ₗ T ≪≫ₗ σ) ↔ CarriesColouredCurves s A f T := by
  refine forall₂_congr fun γ _ => forall₂_congr fun n hn => ?_
  rw [← hσ _ n hn, ← hσ _ n hn, ← σ.conj.injective.eq_iff]
  refine Eq.congr (LinearMap.ext fun v => ?_) rfl
  simp [LinearEquiv.conj_apply]

/-- **The theory depends on `A²` alone**: the representation at `A` gives the one at `-A` through an
isomorphism of the spaces under which the vectors of links correspond up to signs. -/
theorem exists_isSO3Representation_neg (h : IsSO3Representation s r A ρ) :
    ∃ (σ : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ (-A)) (ρ' : Surface.Mod oF (∅ : Set F) →*
        (BHMVSpace s ℂ (-A) ≃ₗ[ℂ] BHMVSpace s ℂ (-A)) ⧸
          Subgroup.center (BHMVSpace s ℂ (-A) ≃ₗ[ℂ] BHMVSpace s ℂ (-A))),
      (∀ L, ∃ u : ℤˣ, σ (BHMVSpace.ofLink s ℂ A L) =
        ((u : ℤ) : ℂ) • BHMVSpace.ofLink s ℂ (-A) L) ∧
      IsSO3Representation s r (-A) ρ' ∧
      ∀ φ (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
        QuotientGroup.mk (σ.symm ≪≫ₗ T ≪≫ₗ σ) = ρ' φ ↔ QuotientGroup.mk T = ρ φ := by
  obtain ⟨σ, hL, hσ⟩ := exists_linearEquiv_neg s A
  have hT (U : BHMVSpace s ℂ (-A) ≃ₗ[ℂ] BHMVSpace s ℂ (-A)) :
      σ.symm ≪≫ₗ (σ ≪≫ₗ U ≪≫ₗ σ.symm) ≪≫ₗ σ = U := LinearEquiv.ext fun v => by simp
  obtain ⟨ρ', hρ', -⟩ := existsUnique_of_forall_exists (s := s) (A := -A) h.1 h.2.1
    (by rw [neg_sq]; exact h.2.2.1) (fun f => by
      obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
      exact ⟨_, (carriesColouredCurves_neg_iff hσ).2 ((h.2.2.2 f T).1 hT)⟩) fun f U U' hU hU' => by
      rw [← hT U] at hU ⊢
      rw [← hT U'] at hU' ⊢
      have e := ((h.2.2.2 f _).2 ((carriesColouredCurves_neg_iff hσ).1 hU)).trans
        ((h.2.2.2 f _).2 ((carriesColouredCurves_neg_iff hσ).1 hU')).symm
      obtain ⟨c, hc⟩ := (QuantumRepresentationSanity.mk_eq_mk_iff s _ _).1 e
      exact (QuantumRepresentationSanity.mk_eq_mk_iff s _ _).2 ⟨c, fun v => by
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hc, map_smul]
        rfl⟩
  refine ⟨σ, ρ', hL, hρ', fun φ T => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [hρ'.2.2.2, h.2.2.2, carriesColouredCurves_neg_iff hσ]

/-- **The index three**: at `A` of order six and at `A` of order three the spaces are lines, and the
trivial homomorphism is the representation of every splitting. -/
theorem isSO3Representation_three_one (s : HeegaardSplitting oF g)
    (hA : IsPrimitiveRoot (A ^ 2) 3) : IsSO3Representation s 3 A 1 := by
  have := s.finrank_and_boundaryless.2
  have key : ∀ B : ℂˣ, (B : ℂ) ^ 2 = B - 1 →
      (∀ T : BHMVSpace s ℂ B ≃ₗ[ℂ] BHMVSpace s ℂ B, ∃ c : ℂ, ∀ v, T v = c • v) ∧
        ∀ (f : F ≃ₜ F) T, CarriesColouredCurves s B f T := fun B hB => by
    refine ⟨fun T => ?_, fun f T => carriesColouredCurves_iff_sq.2 fun γ _ => ?_⟩
    · obtain ⟨c, hc⟩ := s.eq_smul_of_sixth hB (T (BHMVSpace.ofLink s ℂ B ∅))
      refine ⟨c, fun v => ?_⟩
      obtain ⟨a, rfl⟩ := s.eq_smul_of_sixth hB v
      rw [map_smul, hc, smul_comm]
    · rw [curveClass_of_boundaryless, curveClass_of_boundaryless,
        s.skeinOperator_eq_one_of_sixth hB, s.skeinOperator_eq_one_of_sixth hB, one_pow]
      exact T.conj_id
  have h6 : (∀ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, ∃ c : ℂ, ∀ v, T v = c • v) ∧
      ∀ (f : F ≃ₜ F) T, CarriesColouredCurves s A f T := by
    have h1 : ((A : ℂ) ^ 2 - (A - 1)) * ((A : ℂ) ^ 2 - (-A - 1)) = 0 := by
      have h := (IsPrimitiveRoot.coe_units_iff.2 hA).geom_sum_eq_zero (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
      push_cast at h
      linear_combination h
    rcases mul_eq_zero.1 h1 with h | h
    · exact key A (sub_eq_zero.1 h)
    · obtain ⟨h1, h2⟩ := key (-A) (by rw [Units.val_neg, neg_sq]; exact sub_eq_zero.1 h)
      obtain ⟨σ, -, hσ⟩ := exists_linearEquiv_neg s A
      refine ⟨fun T => ?_, fun f T => (carriesColouredCurves_neg_iff hσ).1 (h2 f _)⟩
      obtain ⟨c, hc⟩ := h1 (σ.symm ≪≫ₗ T ≪≫ₗ σ)
      refine ⟨c, fun v => σ.injective ?_⟩
      simpa using hc (σ v)
  refine ⟨by decide, le_rfl, hA, fun f T => iff_of_true ?_ (h6.2 f T)⟩
  rw [MonoidHom.one_apply, QuotientGroup.eq_one_iff, LinearEquiv.mem_center_iff]
  exact h6.1 T

end General

section Torus

open Export.CliffordTorus

variable {A : ℂˣ} (s : HeegaardSplitting Surface.torusOrientation 1) {N : ℕ}
  {ρ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
    (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}

/-- The isomorphism of the spaces at `A` and `-A` takes the even colours to each other. -/
private theorem map_colour {σ : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ (-A)}
    (hσ : ∀ (γ : Set (Circle × Circle)) (n : ℕ), Even n →
      σ.conj (aeval (skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A γ))
          (Chebyshev.S ℂ n)) =
        aeval (skeinOperator s ℂ (-A) (curveClass Surface.torusOrientation ℂ (-A) γ))
          (Chebyshev.S ℂ n)) {u : ℂ}
    (hu : σ (BHMVSpace.ofLink s ℂ A ∅) = u • BHMVSpace.ofLink s ℂ (-A) ∅) (i : ℕ) :
    σ (colour s A (2 * i : ℤ)) = u • colour s (-A) (2 * i : ℤ) := by
  have h (B : ℂˣ) : colour s B (2 * i : ℤ) =
      aeval (slopeOperator s B 1 0) (Chebyshev.S ℂ ((2 * i : ℕ) : ℤ))
        (BHMVSpace.ofLink s ℂ B ∅) := by
    obtain ⟨κ, hκ⟩ := s.exists_algHom_skeinOperator ℂ B
    rw [colour, ← hκ, ← aeval_algHom_apply, hκ, Nat.cast_mul, Nat.cast_ofNat]
    rfl
  rw [h, h, slopeOperator, slopeOperator, ← hσ _ _ (even_two_mul i), ← map_smul, ← hu,
    LinearEquiv.conj_apply_apply, σ.symm_apply_apply]

private theorem pow_eq_neg_one_or (hN : Odd N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N) :
    (A : ℂ) ^ N = -1 ∨ ((-A : ℂˣ) : ℂ) ^ N = -1 := by
  have h : (A : ℂ) ^ N * (A : ℂ) ^ N = 1 := by rw [← mul_pow, ← pow_two, hA.pow_eq_one]
  rcases mul_self_eq_one_iff.1 h with h | h
  · exact Or.inr (by rw [Units.val_neg, hN.neg_pow, h])
  · exact Or.inl h

private theorem coe_sq (hA : IsPrimitiveRoot (A ^ 2) N) : IsPrimitiveRoot ((A : ℂ) ^ 2) N := by
  rw [← Units.val_pow_eq_pow_val]
  exact IsPrimitiveRoot.coe_units_iff.2 hA

variable (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar) (hN : Odd N)
  (h3 : 3 ≤ N) (hA : IsPrimitiveRoot (A ^ 2) N)
include hl hb hN h3 hA

/-- The coloured curves of the torus generate all endomorphisms. -/
theorem adjoin_evenOperators_eq_top : Algebra.adjoin ℂ (evenOperators s A) = ⊤ := by
  have h {p q : ℤ} (hpq : IsCoprime p q) : Surface.IsSimpleClosedCurve (torusCurve p q) :=
    ⟨_, Torus.isEmbedding_slopeMap hpq, rfl⟩
  refine top_le_iff.1 ((adjoin_eq_top s hl hb hN h3 (coe_sq hA)).ge.trans (Algebra.adjoin_mono ?_))
  rintro _ (rfl | rfl)
  · exact ⟨_, h isCoprime_one_right, 2, even_two, rfl⟩
  · exact ⟨_, h isCoprime_one_left, 2, even_two, rfl⟩

omit hA h3 in
/-- **The link on the torus**: the representation by the operators of mapping cylinders is the
`SO(3)` representation. -/
theorem torus_of_isBHMVRepresentation (h : FurtherNotions.IsBHMVRepresentation s N A ρ) :
    IsSO3Representation s N A ρ := by
  have h3 := (FurtherNotions.MappingCylinderSanity.three_le_and_orderOf h).1
  exact isSO3Representation_of_isBHMVRepresentation (adjoin_evenOperators_eq_top s hl hb hN h3
    (h.2.1.pow (by omega) rfl)) h

/-- **The torus**: for every odd `N ≥ 3` and every `A` of order `N` or `2N` there is exactly one
`SO(3)` representation. -/
theorem existsUnique_torus : ∃! ρ, IsSO3Representation s N A ρ := by
  refine existsUnique_of_forall_exists hN h3 hA (fun f => ?_) fun f T T' =>
    mk_eq_mk_of_adjoin_eq_top (adjoin_evenOperators_eq_top s hl hb hN h3 hA)
  rcases pow_eq_neg_one_or hN (coe_sq hA) with h | h
  · obtain ⟨T, hT⟩ := exists_of_diffeomorphism s hl hb hN h3 (coe_sq hA) h f
    exact ⟨T, carriesColouredCurves_of_carriesCurves hT⟩
  · obtain ⟨σ, -, hσ⟩ := exists_linearEquiv_neg s A
    obtain ⟨T, hT⟩ := exists_of_diffeomorphism s hl hb hN h3 (coe_sq (by rwa [neg_sq])) h f
    refine ⟨σ ≪≫ₗ T ≪≫ₗ σ.symm, (carriesColouredCurves_neg_iff hσ).1 ?_⟩
    convert carriesColouredCurves_of_carriesCurves hT using 1
    exact LinearEquiv.ext fun v => by simp

/-- **The matrices of the source.**  In the basis of the even colours `0, 2, …, N - 3` the Dehn
twist `(z, w) ↦ (z, z w)` acts by the diagonal matrix of the `A^(-j (j + 2))`, and
`(z, w) ↦ (w⁻¹, z)` by the matrix `[(i + 1) (j + 1)]`, up to scalars. -/
theorem torus_values (h : IsSO3Representation s N A ρ) :
    (∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A,
      ρ (Torus.modHom Surface.torusOrientation meridianTwist) = QuotientGroup.mk T ∧
      ∀ i : Fin ((N - 1) / 2), T (colour s A (2 * (i : ℕ) : ℤ)) =
        (A : ℂ) ^ (-(2 * (i : ℕ) * (2 * (i : ℕ) + 2)) : ℤ) • colour s A (2 * (i : ℕ) : ℤ)) ∧
    ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A,
      ρ (Torus.modHom Surface.torusOrientation ModularGroup.S) = QuotientGroup.mk T ∧
      ∀ i : Fin ((N - 1) / 2), T (colour s A (2 * (i : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range ((N - 1) / 2), sEntry A (2 * (i : ℕ)) (2 * j) • colour s A (2 * j) := by
  constructor
  · rcases pow_eq_neg_one_or hN (coe_sq hA) with h' | h'
    · obtain ⟨T, hT, hTe⟩ := exists_twist s hl hb hN h3 (coe_sq hA) h'
      exact ⟨T, ((h.2.2.2 _ T).2 (carriesColouredCurves_of_carriesCurves hT)).symm, hTe⟩
    · obtain ⟨σ, hL, hσ⟩ := exists_linearEquiv_neg s A
      obtain ⟨T, hT, hTe⟩ := exists_twist s hl hb hN h3 (coe_sq (by rwa [neg_sq])) h'
      refine ⟨σ ≪≫ₗ T ≪≫ₗ σ.symm, ((h.2.2.2 _ _).2 ((carriesColouredCurves_neg_iff hσ).1 ?_)).symm,
        fun i => σ.injective ?_⟩
      · convert carriesColouredCurves_of_carriesCurves hT using 1
        exact LinearEquiv.ext fun v => by simp
      · obtain ⟨u, hu⟩ := hL ∅
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, σ.apply_symm_apply,
          map_colour s hσ hu, map_smul, hTe, map_smul, map_colour s hσ hu, smul_comm, Units.val_neg,
          Even.neg_zpow]
        exact (even_two_mul _).mul_right _ |>.neg
  · obtain ⟨T, hT, hTe⟩ := exists_swap s hl hb hN h3 (coe_sq hA)
    exact ⟨T, ((h.2.2.2 _ T).2 (carriesColouredCurves_of_carriesCurves hT)).symm, hTe⟩

/-- **The trivial homomorphism** is not the representation of the torus from the index five on: the
Dehn twist does not act by a scalar. -/
theorem not_torus_one (h5 : 5 ≤ N) : ¬ IsSO3Representation s N A 1 := by
  intro h
  obtain ⟨⟨T, hT, hTe⟩, -⟩ := torus_values s hl hb hN h3 hA h
  obtain ⟨c, hc⟩ := LinearEquiv.mem_center_iff.1 ((QuotientGroup.eq_one_iff T).1 hT.symm)
  obtain ⟨e, he⟩ := exists_evenBasis s hl hb hN h3 (coe_sq hA)
  have h1 (i : Fin ((N - 1) / 2)) : c = (A : ℂ) ^ (-(2 * (i : ℕ) * (2 * (i : ℕ) + 2)) : ℤ) :=
    smul_left_injective ℂ (he i ▸ e.ne_zero i) ((hc _).symm.trans (hTe i))
  have h0 := (h1 ⟨0, by omega⟩).symm.trans (h1 ⟨1, by omega⟩)
  have h8 : ((A : ℂ) ^ 2) ^ 4 = 1 := by
    rw [← pow_mul, ← zpow_natCast, ← inv_inj, ← zpow_neg, inv_one]
    simpa using h0.symm
  have := Nat.le_of_dvd (by norm_num) ((coe_sq hA).dvd_of_pow_eq_one _ h8)
  obtain ⟨k, rfl⟩ := hN
  omega

end Torus

/-- **The torus has its representations**: the Clifford torus gives it a splitting `s`, and on the
space of `s` there is exactly one representation for every odd `N ≥ 3` and every `A` of order `N` or
`2N`; from `N = 5` on it is not the trivial homomorphism. -/
theorem exists_torus : ∃ s : HeegaardSplitting Surface.torusOrientation 1,
    (s.lower = Clifford.lower ∧ s.bicollar = Clifford.bicollar) ∧
      ∀ (N : ℕ) (A : ℂˣ), Odd N → 3 ≤ N → IsPrimitiveRoot (A ^ 2) N →
        ∃ ρ, IsSO3Representation s N A ρ ∧ (∀ ρ', IsSO3Representation s N A ρ' → ρ' = ρ) ∧
          (5 ≤ N → ρ ≠ 1) := by
  obtain ⟨s, hl, hb⟩ := Clifford.exists_splitting
  refine ⟨s, ⟨hl, hb⟩, fun N A hN h3 hA => ?_⟩
  obtain ⟨ρ, hρ, hu⟩ := existsUnique_torus s hl hb hN h3 hA
  exact ⟨ρ, hρ, hu, fun h5 h => not_torus_one s hl hb hN h3 hA h5 (h ▸ hρ)⟩

end

end WRT.SO3RepresentationSanity
