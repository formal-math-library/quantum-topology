/-
Implementers of mapping classes are the automorphisms that carry coloured curves.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.Implementer
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.EvenTransfer
import Canon.WRT.SO3Representation

/-!
# Coloured curves and implementers at order `2r`

At a primitive `2r`-th root of unity with `r` odd the colours `1` and `r - 3` of a curve have the
same operator.  So an automorphism that carries the curves with even colours as a diffeomorphism
does also carries the curves themselves.  They generate the skein algebra, and the automorphism
implements the diffeomorphism.  The classes of the implementers modulo the centre are a projective
action of the mapping class group.

## Main results

* `WRT.isPrimitiveRoot_or_neg`: the sign that gives a parameter the order `2r`.
* `WRT.carriesColouredCurves_iff_intertwines`: the implementers by coloured curves.
* `WRT.exists_monoidHom_mk_eq_iff_intertwines`: the projective action.
-/

noncomputable section

open Polynomial Skein
open scoped Manifold ContDiff

namespace WRT

/-- If `a²` has an odd order `r`, then `a` or `-a` has the order `2r`. -/
theorem isPrimitiveRoot_or_neg {r : ℕ} (hr : Odd r) {a : ℂ}
    (ha : IsPrimitiveRoot (a ^ 2) r) :
    IsPrimitiveRoot a (2 * r) ∨ IsPrimitiveRoot (-a) (2 * r) := by
  have h {b : ℂ} (hb : IsPrimitiveRoot (b ^ 2) r) (h1 : b ^ r = -1) :
      IsPrimitiveRoot b (2 * r) := by
    refine ⟨by rw [pow_mul, hb.pow_eq_one], fun l hl => ?_⟩
    obtain ⟨k, rfl⟩ := hb.dvd_of_pow_eq_one l (by rw [← pow_mul, mul_comm, pow_mul, hl, one_pow])
    rw [pow_mul, h1, neg_one_pow_eq_one_iff_even (by norm_num)] at hl
    rw [mul_comm]
    exact mul_dvd_mul_left r hl.two_dvd
  rcases sq_eq_one_iff.1 ((pow_right_comm a r 2).trans ha.pow_eq_one) with h1 | h1
  · exact .inr (h (by rwa [neg_sq]) (by rw [hr.neg_pow, h1]))
  · exact .inl (h ha h1)

/-- Where `S_n` and `T_(n+1) + 2` vanish, the colours `1` and `n - 2` agree. -/
private theorem aeval_chebyshevS_sub_two {B : Type*} [Ring B] [Algebra ℂ B] {x : B} {n : ℤ}
    (hS : aeval x (Chebyshev.S ℂ n) = 0) (hC : aeval x (Chebyshev.C ℂ (n + 1) + 2) = 0) :
    aeval x (Chebyshev.S ℂ (n - 2)) = x := by
  have h := congrArg (aeval x) (Chebyshev.S_eq_X_mul_S_add_C ℂ n)
  rw [map_add, map_ofNat, add_eq_zero_iff_eq_neg] at hC
  rw [map_mul, map_add, map_mul, hS, mul_zero, zero_add, hC, map_ofNat] at h
  have h₁ : aeval x (Chebyshev.S ℂ (n + 1)) = -1 :=
    smul_right_injective B (two_ne_zero (α := ℂ)) (by
      simp only [two_smul, ← two_mul]
      rw [h, mul_neg_one])
  rw [Chebyshev.S_sub_two, map_sub, map_mul, aeval_X, hS, Chebyshev.S_sub_one, map_sub, map_mul,
    hS, h₁]
  simp

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} (s : HeegaardSplitting o g) {A : ℂˣ}
  {ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)}

/-- At order `2r` with `r = 2m + 1`, the colours `1` and `r - 3` of a curve have one operator. -/
private theorem aeval_chebyshevS_skeinOperator (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) {m : ℕ}
    (hm : 1 ≤ m) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {C : Set S}
    (hC : Surface.IsSmoothLoop (𝓡 2) C) :
    aeval (skeinOperator s ℂ A (curveClass o ℂ A C)) (Chebyshev.S ℂ (2 * (m - 1) : ℕ)) =
      skeinOperator s ℂ A (curveClass o ℂ A C) := by
  obtain ⟨γ, rfl⟩ := hC.exists_simpleClosedCurve
  obtain ⟨h, h'⟩ := s.aeval_skeinOperator_curveClass_eq_zero hm hA ρ hρ γ
  rw [← hρ, show ((2 * (m - 1) : ℕ) : ℤ) = (2 * m : ℕ) - 2 by omega]
  exact aeval_chebyshevS_sub_two h (by exact_mod_cast h')

/-- **Implementers by coloured curves.**  At order `2r` with `r = 2m + 1` an automorphism carries
coloured curves as `f` does exactly when it is an implementer of `f`. -/
theorem carriesColouredCurves_iff_intertwines (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) {m : ℕ}
    (hm : 1 ≤ m) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (f : Surface.diffeoGroup o (∅ : Set S)) (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) :
    CarriesColouredCurves s A f T ↔ s.Intertwines A f T := by
  rw [s.intertwines_iff hρ]
  have hiff (x) : T.toLinearMap * ρ x = ρ (diffeoAct f x) * T.toLinearMap ↔
      T.conjAlgEquiv ℂ (ρ x) = ρ (diffeoAct f x) := by
    rw [LinearEquiv.conjAlgEquiv_apply, ← LinearMap.comp_assoc,
      LinearEquiv.comp_toLinearMap_symm_eq]
    rfl
  let Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S := ⟨(f : S ≃ₜ S).toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
    Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩
  have hact (C : Set S) : diffeoAct (R := ℂ) (A := A) f (curveClass o ℂ A C) =
      curveClass o ℂ A ((f : S ≃ₜ S) '' C) :=
    SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint Φ f.2.1.1.2.2
      (fun _ => BoundarylessManifold.isInteriorPoint) C
  simp only [hiff]
  refine ⟨fun h x => ?_, fun h γ _ n _ => ?_⟩
  · have key : (T.conjAlgEquiv ℂ).toAlgHom.comp ρ = ρ.comp (diffeoAct f) := by
      refine AlgHom.ext_of_adjoin_eq_top
        (KCF.adjoin_curveClass_eq_top finrank_euclideanSpace_fin o ℂ A) ?_
      rintro _ ⟨γ, hinj, hγ, hd, rfl⟩
      have hC : Surface.IsSmoothLoop (𝓡 2) (Set.range γ) := by
        have hC := Surface.isSmoothLoop_range_of_periodic hγ (Circle.periodic_exp.comp γ) hd
          fun s t hst => by
            obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hinj hst)
            exact ⟨k, by linarith⟩
        rwa [show (fun t : ℝ => γ (Circle.exp t)) = γ ∘ Circle.exp from rfl,
          Circle.exp_surjective.range_comp] at hC
      have hf : Surface.IsSmoothLoop (𝓡 2) ((f : S ≃ₜ S) '' Set.range γ) := hC.image_diffeomorph Φ
      have h' := h _ hC.isSimpleClosedCurve (2 * (m - 1)) (even_two_mul _)
      rwa [aeval_chebyshevS_skeinOperator s hρ hm hA hC,
        aeval_chebyshevS_skeinOperator s hρ hm hA hf, ← hρ, ← hρ, ← hact] at h'
    exact AlgHom.congr_fun key x
  · rw [← hρ, ← hρ, ← hact, ← h]
    exact (aeval_algHom_apply (T.conjAlgEquiv ℂ) _ _).symm

omit [CompactSpace S] in
/-- **The projective action.**  Where every mapping class has an implementer and the operators are
all endomorphisms, the classes of the implementers modulo the centre are a homomorphism. -/
theorem exists_monoidHom_mk_eq_iff_intertwines (hρ : ∀ x, ρ x = skeinOperator s ℂ A x)
    (hsurj : Function.Surjective ρ)
    (h : ∀ f : Surface.diffeoGroup o (∅ : Set S), ∃ T, s.Intertwines A f T) :
    ∃ R : Surface.Mod o (∅ : Set S) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
        Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
      ∀ f T, QuotientGroup.mk T = R (QuotientGroup.mk f) ↔ s.Intertwines A f T := by
  have hiff (f : Surface.diffeoGroup o (∅ : Set S)) (T) : s.Intertwines A f T ↔
      ∀ x, LinearEquiv.conjAlgAut ℂ _ T (ρ x) = ρ (diffeoAct f x) := by
    simp only [s.intertwines_iff hρ, LinearEquiv.conjAlgAut_apply, ← LinearMap.comp_assoc,
      LinearEquiv.comp_toLinearMap_symm_eq]
    rfl
  have hext {α β : Module.End ℂ (BHMVSpace s ℂ A) ≃ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)}
      (h : ∀ x, α (ρ x) = β (ρ x)) : α = β := AlgEquiv.ext (hsurj.forall.2 h)
  choose T hT using h
  simp only [hiff] at hT ⊢
  let α : Surface.diffeoGroup o (∅ : Set S) →* _ :=
    MonoidHom.mk' (fun f => LinearEquiv.conjAlgAut ℂ _ (T f)) fun f g => hext fun x => by
      rw [AlgEquiv.mul_apply, hT, hT, hT, diffeoAct_mul]
  let β : Surface.Mod o (∅ : Set S) →* _ := QuotientGroup.lift _ α fun f hf => hext fun x => by
    refine (hT f x).trans (congrArg ρ ?_)
    rw [diffeoAct_eq_of_mk_eq (g := f) (h := 1) ((QuotientGroup.eq_one_iff f).2 hf), diffeoAct_one]
  let e := LinearEquiv.quotientCenterEquivAlgAut ℂ (BHMVSpace s ℂ A)
  refine ⟨e.symm.toMonoidHom.comp β, fun f T' => ?_⟩
  have hβ : e (e.symm (β (QuotientGroup.mk f))) = LinearEquiv.conjAlgAut ℂ _ (T f) :=
    e.apply_symm_apply _
  rw [← e.injective.eq_iff]
  exact ⟨fun h x => (DFunLike.congr_fun (h.trans hβ) (ρ x)).trans (hT f x),
    fun h => (hext fun x => (h x).trans (hT f x).symm).trans hβ.symm⟩

end WRT

end
