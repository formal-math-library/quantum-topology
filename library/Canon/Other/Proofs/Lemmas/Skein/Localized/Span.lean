import Canon.Other.Proofs.Lemmas.Algebra.GenericPointCount
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupEquiv
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.KnotExistence
import Canon.Other.Proofs.Lemmas.CharacterVariety.SharedEigenvector
import Canon.Other.Proofs.Lemmas.CharacterVariety.ZeroDimensional
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Abelianization
import Canon.Other.Proofs.Lemmas.Skein.Localized.TwoBridgeFibre
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianNormalClosure

/-!
# Spanning the localised skein module by counting characters

If the character ring of a knot group is reduced, at most `d` characters of irreducible
representations lie over all but finitely many traces of the meridian, and the localised skein
module is finitely generated, then `d + 1` elements span that module: at `t = -1` it is a
semilinear image of the character ring, and the reducible characters give one more point.

## Main results

* `Canon.CharacterVariety.exists_span_characterRing`
* `Canon.Knot.exists_span_of_character_count`
-/

noncomputable section

open Set IsLocalRing
open scoped Manifold ContDiff MatrixGroups Polynomial
open Canon.Skein Canon.CharacterVariety

set_option maxSynthPendingDepth 3

namespace Canon

namespace CharacterVariety

variable {G : Type*} [Group G] {μ : G}

/-- Where `μ` normally generates, reducible representations with one trace at `μ` have one
character. -/
theorem character_eq_of_isReducible (hn : Subgroup.normalClosure ({μ} : Set G) = ⊤)
    {ρ ρ' : G →* SL(2, ℂ)} (h : ¬IsIrreducible ρ) (h' : ¬IsIrreducible ρ')
    (htr : (ρ μ).1.trace = (ρ' μ).1.trace) : character ρ = character ρ' := by
  obtain ⟨v, hv, hρ⟩ := not_not.1 h
  obtain ⟨v', hv', hρ'⟩ := not_not.1 h'
  obtain ⟨σ, hσ, hσc⟩ := exists_commute_of_common_eigenvector hv hρ
  obtain ⟨σ', hσ', hσc'⟩ := exists_commute_of_common_eigenvector hv' hρ'
  rw [← hσc, ← hσc']
  funext g
  obtain ⟨p, hp⟩ := exists_trace_eq_eval hn g
  change (σ g).1.trace = (σ' g).1.trace
  rw [hp σ hσ, hp σ' hσ']
  congr 1
  exact (congrFun hσc μ).trans (htr.trans (congrFun hσc' μ).symm)

/-- A point of the character ring has the traces of a representation. -/
theorem exists_trace_eq_apply [Group.FG G] (φ : characterRing G →ₐ[ℂ] ℂ) :
    ∃ ρ : G →* SL(2, ℂ), ∀ g, φ (traceElement G g) = (ρ g).1.trace := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 ‹Group.FG G›
  obtain ⟨n, a, rfl⟩ := hfin.fin_embedding
  obtain ⟨ρ, hρ⟩ := exists_evalRepresentation_eq (a := a) hS (B := characterRing G) le_rfl
    (fun g => (traceElement G g).2) φ
  exact ⟨ρ, fun g => (hρ _).symm.trans (evalRepresentation_trace ρ g)⟩

/-- If at most `d` characters of irreducible representations lie over all but finitely many traces
at a normal generator, then `d + 1` elements of the reduced character ring span it over the
polynomials in that trace, up to a polynomial factor. -/
theorem exists_span_characterRing [Group.FG G] [IsReduced (characterRing G)]
    (hn : Subgroup.normalClosure ({μ} : Set G) = ⊤) {d : ℕ} (S : Finset ℂ)
    (hd : ∀ x₀ ∉ S, ∀ ρ : Fin (d + 1) → G →* SL(2, ℂ),
      (∀ i, IsIrreducible (ρ i) ∧ (ρ i μ).1.trace = x₀) →
        ¬Function.Injective fun i => character (ρ i)) :
    let _ : Algebra ℂ[X] (characterRing G) :=
      (Polynomial.aeval (R := ℂ) (traceElement G μ)).toRingHom.toAlgebra
    ∃ g : Fin (d + 1) → characterRing G, ∀ f : characterRing G, ∃ p : ℂ[X], p ≠ 0 ∧
      p • f ∈ Submodule.span ℂ[X] (Set.range g) := by
  intro alg
  have := finiteType_characterRing (G := G)
  have : IsScalarTower ℂ ℂ[X] (characterRing G) :=
    IsScalarTower.of_algebraMap_eq fun r => (Polynomial.aeval_C _ r).symm
  refine exists_span_of_point_count S fun x₀ hx₀ φ hφ hinj => ?_
  choose ρ hρ using fun j => exists_trace_eq_apply (φ j)
  have hx : ∀ j, (ρ j μ).1.trace = x₀ := fun j => by
    rw [← hρ, ← hφ j]
    exact congrArg (φ j) (Polynomial.aeval_X (R := ℂ) _).symm
  have hchar : ∀ i j, character (ρ i) = character (ρ j) → i = j := fun i j h => by
    refine hinj (AlgHom.ext_of_adjoin_eq_top (R := ℂ) adjoin_range_traceElement ?_)
    rintro _ ⟨g, rfl⟩
    rw [hρ, hρ]
    exact congrFun h g
  by_cases hall : ∀ j, IsIrreducible (ρ j)
  · exact hd x₀ hx₀ (fun i => ρ i.castSucc) (fun i => ⟨hall _, hx _⟩)
      fun i i' h => Fin.castSucc_injective _ (hchar _ _ h)
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    refine hd x₀ hx₀ (fun i => ρ (j₀.succAbove i)) (fun i => ⟨?_, hx _⟩)
      fun i i' h => Fin.succAbove_right_injective (hchar _ _ h)
    by_contra hi
    exact Fin.succAbove_ne j₀ i
      (hchar _ _ (character_eq_of_isReducible hn hi hj₀ ((hx _).trans (hx _).symm)))

end CharacterVariety

namespace Knot

variable (K : Knot)

/-- The group of the complement of the core of a tube about a knot has a homomorphism to `ℤ` that
takes the meridian to one. -/
theorem exists_degree_meridianClass {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hK : tubeCore τ = K.1.sphereImage) :
    ∃ deg : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* Multiplicative ℤ,
      deg hτ.meridianClass = Multiplicative.ofAdd 1 := by
  have hx : ∀ x : ↥(tubeCore τ)ᶜ,
      Nonempty (Abelianization (FundamentalGroup ↥(tubeCore τ)ᶜ x) ≃* Multiplicative ℤ) := by
    rw [hK]
    exact K.nonempty_abelianization_mulEquiv
  obtain ⟨a⟩ := hx (hτ.torusToCompl (1, 1))
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
    (hτ.zpowers_meridianClass ▸ Subgroup.mem_top (a.symm (Multiplicative.ofAdd 1)))
  have h1 : i * (a (Abelianization.of hτ.meridianClass)).toAdd = 1 := by
    simpa [toAdd_zpow] using congrArg (fun y => (a y).toAdd) hi
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨a.toMonoidHom.comp Abelianization.of, Multiplicative.toAdd.injective h⟩
  · exact ⟨(a.trans (MulEquiv.inv _)).toMonoidHom.comp Abelianization.of,
      Multiplicative.toAdd.injective (by simp [h])⟩

-- The quotient of the tensor product makes instance unification slow.
set_option maxHeartbeats 800000 in
/-- A knot with reduced character ring and at most `d` characters of irreducible representations
over all but finitely many traces of the meridian has its localised skein module, when that is
finitely generated, spanned by `d + 1` elements. -/
theorem exists_span_of_character_count [Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule]
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hK : tubeCore τ = K.1.sphereImage)
    [IsReduced (characterRing (FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1))))]
    {d : ℕ} (S : Finset ℂ)
    (hd : ∀ x₀ ∉ S,
      ∀ ρ : Fin (d + 1) → FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* SL(2, ℂ),
        (∀ i, IsIrreducible (ρ i) ∧ (ρ i hτ.meridianClass).1.trace = x₀) →
          ¬Function.Injective fun i => character (ρ i)) :
    ∃ u : Fin (d + 1) → K.LocalizedSkeinModule,
      Submodule.span LocalizedMeridianRing (range u) = ⊤ := by
  classical
  have : PathConnectedSpace K.sphereComplement := K.1.pathConnectedSpace_compl_sphereImage
  obtain ⟨deg, hdeg⟩ := K.exists_degree_meridianClass hτ hK
  obtain ⟨x₀, e, -, -, -, -, hmer⟩ := K.exists_loopTrace_meridianCurve_eq hτ hK deg hdeg
  have := fg_fundamentalGroup_compl_tubeCore hτ (hτ.torusToCompl (1, 1))
  have : Group.FG (FundamentalGroup K.sphereComplement x₀) :=
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have := isReduced_characterRing_of_mulEquiv e
  set μ := e hτ.meridianClass
  have hn : Subgroup.normalClosure ({μ} : Set (FundamentalGroup K.sphereComplement x₀)) = ⊤ := by
    have h := congrArg (Subgroup.map e.toMonoidHom) hτ.normalClosure_meridianClass
    rw [Subgroup.map_normalClosure _ _ e.surjective, Set.image_singleton,
      Subgroup.map_top_of_surjective _ e.surjective] at h
    exact h
  obtain ⟨g, hg⟩ := exists_span_characterRing hn S fun x hx ρ hρ hinj => by
    refine hd x hx (fun i => (ρ i).comp e.toMonoidHom) (fun i => ⟨?_, (hρ i).2⟩) fun i j h => ?_
    · rintro ⟨v, hv, hv'⟩
      exact (hρ i).1 ⟨v, hv, fun y => by simpa using hv' (e.symm y)⟩
    · exact hinj (funext fun y => by simpa [character] using congrFun h (e.symm y))
  obtain ⟨θ, hsmul, hx, -, hsurj⟩ :=
    K.exists_fibreMap (a := μ) fun f hf => hmer (universalRepresentation _) f hf
  let _ : Algebra ℂ[X] (characterRing (FundamentalGroup K.sphereComplement x₀)) :=
    (Polynomial.aeval (R := ℂ) (traceElement _ μ)).toRingHom.toAlgebra
  have hθ : ∀ (p : ℂ[X]) f, θ (p • f) =
      Polynomial.eval₂ (algebraMap ℂ LocalizedMeridianRing) (-meridianValue) p • θ f := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro f; simp [add_smul, hp, hq]
    | monomial k r =>
      intro f
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Polynomial.aeval_monomial, Polynomial.eval₂_monomial, ← Algebra.smul_def,
        smul_mul_assoc, hsmul, mul_smul]
      congr 1
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', pow_succ', mul_assoc, hx, ih, mul_smul]
  choose u hu using fun i : Fin (d + 1) =>
    Submodule.mkQ_surjective (maximalIdeal LocalizedMeridianRing •
      (⊤ : Submodule LocalizedMeridianRing K.LocalizedSkeinModule)) (θ (g i))
  refine ⟨u, top_le_iff.1 <| Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson _)
    (K.sup_maximalIdeal_eq_top_of_forall_mem θ hsurj fun f => ?_).ge⟩
  obtain ⟨p, hp, hpf⟩ := hg f
  refine (Submodule.smul_mem_iff_of_isUnit _ (isUnit_eval₂_neg_meridianValue hp)).1 ?_
  rw [← hθ]
  generalize p • f = f' at hpf
  induction hpf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨u i, Submodule.subset_span (mem_range_self _), hu i⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [hθ]; exact Submodule.smul_mem _ _ hy

end Knot

end Canon

end
