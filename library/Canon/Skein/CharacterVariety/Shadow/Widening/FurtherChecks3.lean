import Canon.Skein.CharacterVariety.Shadow
import Mathlib.RingTheory.Invariant.Basic

open scoped MatrixGroups Pointwise

noncomputable section

namespace Skein.Shadow.FurtherChecks3

section Twist

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

theorem signTwistRepRing_entry (u : G →* ℤˣ) (g : G) (i k : Fin 2) :
    signTwistRepRing R u
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k) =
      ((u g : ℤ) : SLRepRing R 2 G) *
        (universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k :=
  MvPolynomial.aeval_X (R := R) _ (g, i, k)

theorem signTwistRepRing_one' : signTwistRepRing R (1 : G →* ℤˣ) = AlgHom.id R _ :=
  Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun ⟨g, i, k⟩ => by
    change signTwistRepRing R (1 : G →* ℤˣ)
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k) =
      (universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k
    rw [signTwistRepRing_entry, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_mul]

theorem signTwistRepRing_mul' (u v : G →* ℤˣ) :
    signTwistRepRing R (u * v) = (signTwistRepRing R u).comp (signTwistRepRing R v) :=
  Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun ⟨g, i, k⟩ => by
    change signTwistRepRing R (u * v)
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k) =
      signTwistRepRing R u (signTwistRepRing R v
        ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k))
    rw [signTwistRepRing_entry, signTwistRepRing_entry, map_mul, map_intCast,
      signTwistRepRing_entry, MonoidHom.mul_apply, Units.val_mul, Int.cast_mul]
    ring

def twistHom (H : Subgroup (G →* ℤˣ)) :
    H →* (characterRing R 2 G ≃ₐ[R] characterRing R 2 G) where
  toFun u := signTwistCharacterRing R u.1
  map_one' := AlgEquiv.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (signTwistRepRing_one' R (G := G)) x.1)
  map_mul' u v := AlgEquiv.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (signTwistRepRing_mul' R u.1 v.1) x.1)

abbrev twistAction (H : Subgroup (G →* ℤˣ)) : MulSemiringAction H (characterRing R 2 G) :=
  MulSemiringAction.compHom _ (twistHom R H)

theorem signTwistCharacterRing_invariant {H : Subgroup (G →* ℤˣ)} {u : G →* ℤˣ} (hu : u ∈ H)
    (a : twistInvariantCharacterRing R H) : signTwistCharacterRing R u a.1 = a.1 :=
  (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 a.2 ⟨u, hu⟩)

theorem isInvariant (H : Subgroup (G →* ℤˣ)) :
    letI := twistAction R H
    Algebra.IsInvariant (twistInvariantCharacterRing R H) (characterRing R 2 G) H := by
  let := twistAction R H
  refine ⟨fun b hb => ⟨⟨b, Algebra.mem_iInf.2 fun u => (AlgHom.mem_equalizer _ _ _).2 ?_⟩, rfl⟩⟩
  exact hb u

theorem smulCommClass (H : Subgroup (G →* ℤˣ)) :
    letI := twistAction R H
    SMulCommClass H (twistInvariantCharacterRing R H) (characterRing R 2 G) := by
  let := twistAction R H
  refine ⟨fun u a b => ?_⟩
  change signTwistCharacterRing R u.1 (a.1 * b) = a.1 * signTwistCharacterRing R u.1 b
  rw [map_mul, signTwistCharacterRing_invariant R u.2 a]

theorem signTwistRepRing_mk_congr (u v : G →* ℤˣ) (p : MvPolynomial (G × Fin 2 × Fin 2) R)
    (h : ∀ i ∈ p.vars, u i.1 = v i.1) :
    signTwistRepRing R u (Ideal.Quotient.mk _ p) = signTwistRepRing R v (Ideal.Quotient.mk _ p) :=
  MvPolynomial.hom_congr_vars (f₁ := (signTwistRepRing R u).toRingHom.comp (Ideal.Quotient.mk _))
    (f₂ := (signTwistRepRing R v).toRingHom.comp (Ideal.Quotient.mk _))
    (RingHom.ext fun r => by
      change signTwistRepRing R u (algebraMap R _ r) = signTwistRepRing R v (algebraMap R _ r)
      rw [AlgHom.commutes, AlgHom.commutes])
    (fun ⟨g, i, k⟩ hi _ => by
      change signTwistRepRing R u
          ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k) =
        signTwistRepRing R v
          ((universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)) i k)
      rw [signTwistRepRing_entry, signTwistRepRing_entry, h _ hi])
    rfl

theorem finite_range_twistHom (H : Subgroup (G →* ℤˣ)) (b : characterRing R 2 G) :
    (Set.range fun u : H => twistHom R H u b).Finite := by
  classical
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective b.1
  let s : Finset G := p.vars.image Prod.fst
  let r : H → (s → ℤˣ) := fun u i => u.1 i.1
  let k : Set.range r → characterRing R 2 G := fun w => twistHom R H w.2.choose b
  refine (Set.finite_range k).subset ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨⟨r u, u, rfl⟩, Subtype.ext ?_⟩
  change signTwistRepRing R _ b.1 = signTwistRepRing R u.1 b.1
  rw [← hp]
  refine signTwistRepRing_mk_congr R _ _ p fun i hi => ?_
  have := congr_fun (Exists.choose_spec (⟨u, rfl⟩ : ∃ c, r c = r u)) ⟨i.1, ?_⟩
  · exact this
  · exact Finset.mem_image_of_mem Prod.fst hi

theorem isIntegral (H : Subgroup (G →* ℤˣ)) :
    Algebra.IsIntegral (twistInvariantCharacterRing R H) (characterRing R 2 G) := by
  refine ⟨fun b => ?_⟩
  let σ := twistHom R H
  let O := (finite_range_twistHom R H b).toFinset
  let P : Polynomial (characterRing R 2 G) := ∏ c ∈ O, (Polynomial.X - Polynomial.C c)
  have hmem : ∀ u : H, ∀ c, c ∈ O ↔ σ u c ∈ O := fun u c => by
    simp only [O, Set.Finite.mem_toFinset, Set.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨u * v, by rw [map_mul, AlgEquiv.mul_apply]⟩
    · rintro ⟨v, hv⟩
      refine ⟨u⁻¹ * v, ?_⟩
      rw [map_mul, AlgEquiv.mul_apply, hv, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, AlgEquiv.one_apply]
  have hP : ∀ u : H, P.map (σ u).toRingEquiv.toRingHom = P := fun u => by
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Finset.prod_equiv (σ u).toEquiv (hmem u) fun _ _ => rfl
  have hlifts : P ∈ Polynomial.lifts (algebraMap (twistInvariantCharacterRing R H) _) := by
    refine (Polynomial.lifts_iff_coeff_lifts P).2 fun n => ⟨⟨P.coeff n, Algebra.mem_iInf.2 fun u =>
      (AlgHom.mem_equalizer _ _ _).2 ?_⟩, rfl⟩
    change σ u (P.coeff n) = P.coeff n
    conv_rhs => rw [← hP u]
    rw [Polynomial.coeff_map]
    rfl
  obtain ⟨q, hq1, -, hq2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts
    (Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C c)
  refine ⟨q, hq2, ?_⟩
  rw [← Polynomial.eval_map, hq1, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := b) ?_ ?_
  · simp only [O, Set.Finite.mem_toFinset, Set.mem_range]
    exact ⟨1, by rw [map_one, AlgEquiv.one_apply]⟩
  · rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

end Twist

section Quotient

variable {G : Type*} [Group G]

theorem comap_signTwist {H : Subgroup (G →* ℤˣ)} {u : G →* ℤˣ} (hu : u ∈ H)
    (x : sl2CharacterVariety G) :
    (sl2CharacterVariety.signTwist u x).asIdeal.comap (twistInvariantCharacterRing ℂ H).val =
      x.asIdeal.comap (twistInvariantCharacterRing ℂ H).val := by
  ext a
  change signTwistCharacterRing ℂ u a.1 ∈ x.asIdeal ↔ a.1 ∈ x.asIdeal
  rw [signTwistCharacterRing_invariant ℂ hu a]

theorem exists_comap_eq (H : Subgroup (G →* ℤˣ))
    (y : MaximalSpectrum (twistInvariantCharacterRing ℂ H)) :
    ∃ x : sl2CharacterVariety G,
      x.asIdeal.comap (twistInvariantCharacterRing ℂ H).val = y.asIdeal := by
  have := isIntegral ℂ H
  obtain ⟨Q, hQ, hQy⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := characterRing ℂ 2 G) y.asIdeal (fun a ha => by
      have ha' : a = 0 := Subtype.ext ha
      rw [ha']
      exact y.asIdeal.zero_mem)
  exact ⟨⟨Q, hQ⟩, hQy⟩

theorem comap_eq_comap_iff (H : Subgroup (G →* ℤˣ)) [Finite H] (x x' : sl2CharacterVariety G) :
    x.asIdeal.comap (twistInvariantCharacterRing ℂ H).val =
        x'.asIdeal.comap (twistInvariantCharacterRing ℂ H).val ↔
      ∃ u ∈ H, sl2CharacterVariety.signTwist u x = x' := by
  constructor
  · intro h
    let _ : Algebra (twistInvariantCharacterRing ℂ H) (characterRing ℂ 2 G) := inferInstance
    let := twistAction ℂ H
    have := isInvariant ℂ H
    have := smulCommClass ℂ H
    obtain ⟨v, hv⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
      (twistInvariantCharacterRing ℂ H) (characterRing ℂ 2 G) H x.asIdeal x'.asIdeal h
    refine ⟨(v⁻¹ : H).1, (v⁻¹ : H).2, MaximalSpectrum.ext (Ideal.ext fun z => ?_)⟩
    rw [hv, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  · rintro ⟨u, hu, rfl⟩
    exact (comap_signTwist hu x).symm

end Quotient

end Skein.Shadow.FurtherChecks3

end
