import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRingDomain
import Canon.Other.Proofs.Lemmas.CharacterVariety.EqualCharacters
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.RegularPoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.TwistExtension
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.SmallGenus
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.TwistDerivation
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcOrbit

/-!
# Derivations lift at the regular points of the character variety of a closed surface

The standard surface is carried to a surface of genus at least two by diffeomorphisms for which the
traces of the first curves of the handles generate the coordinate ring. Each gives a derivation of
the coordinate ring that lifts to the skein algebra and has the value of the twist along that
curve, and these derivations have a dual system at every irreducible character, so at every regular
point.

## Main results

* `Canon.exists_lifts_of_genus_ge_two`: irreducible characters of surfaces of genus at least two;
* `Canon.exists_lifts_of_regular`: all connected closed surfaces.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups

namespace Canon

open CharacterVariety SurfaceWord

/-- A surjective homomorphism pushes generating families of trace functions forward. -/
theorem CharacterVariety.adjoin_regularTraceFunction_map {π π' : Type*} [Group π] [Group π']
    {f : π' →* π} (hf : Function.Surjective f) {J : Type*} {w : J → π'}
    (hw : Algebra.adjoin ℂ (Set.range fun j => regularTraceFunction π' (w j)) = ⊤) :
    Algebra.adjoin ℂ (Set.range fun j => regularTraceFunction π (f (w j))) = ⊤ := by
  let r : (characterVariety π' → ℂ) →ₐ[ℂ] characterVariety π → ℂ :=
    { toFun := fun F χ => F ⟨χ.1 ∘ f, by
        obtain ⟨ρ, hρ⟩ := χ.2
        exact ⟨ρ.comp f, funext fun z => congrFun hρ (f z)⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hval : ∀ z, r (regularTraceFunction π' z).1 = (regularTraceFunction π (f z)).1 :=
    fun _ => rfl
  refine Subalgebra.map_injective (f := (coordinateRing π).val) Subtype.val_injective ?_
  have h := congrArg (fun T => (T.map (coordinateRing π').val).map r) hw
  simp only [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, Subalgebra.range_val] at h ⊢
  refine h.trans ?_
  rw [coordinateRing, AlgHom.map_adjoin, ← Set.range_comp, coordinateRing]
  exact congrArg _ (hf.range_comp (traceFunction π))

/-- A diffeomorphism of surfaces is bijective on fundamental groups. -/
theorem bijective_mapOfEq_diffeomorph {F F' : Type*} [TopologicalSpace F] [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') {x : F} {y : F'} (h : φ x = y) :
    Function.Bijective (FundamentalGroup.mapOfEq ⟨φ, φ.continuous⟩ h) := by
  subst h
  have e : FundamentalGroup.mapOfEq ⟨φ, φ.continuous⟩ (rfl : φ x = φ x) =
      FundamentalGroup.map ⟨φ, φ.continuous⟩ x := MonoidHom.ext fun a =>
    (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  rw [e]
  exact (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    φ.toHomeomorph.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _

variable (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]

open StandardSurface HandlebodyProfile RegularFunction CharacterVariety.Tangent SkeinAlgebra

omit [ConnectedSpace S.carrier] in
/-- The fundamental group of a closed surface of genus `g` is the surface group of genus `g`. -/
theorem nonempty_mulEquiv_orientableWord [PathConnectedSpace S.carrier] (x : S.carrier) {g : ℕ}
    (h : IsSurfaceOfType g 0 S.carrier) :
    Nonempty (FundamentalGroup S.carrier x ≃* PresentedGroup {orientableWord g}) := by
  obtain ⟨e₁, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S h
  let φ₀ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.carrier := e₁.symm
  let c : Path x (φ₀ (base g)) := PathConnectedSpace.somePath _ _
  exact ⟨(MulEquiv.ofBijective
    (((FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm).toMonoidHom.comp
    (FundamentalGroup.mapOfEq ⟨φ₀, φ₀.continuous⟩ rfl)).comp (presentation g))
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm).bijective.comp
        (bijective_mapOfEq_diffeomorph φ₀ rfl)).comp
          ⟨presentation_injective g, presentation_surjective⟩)).symm⟩

/-- On a surface of genus at least two derivations lift and span at every irreducible character. -/
theorem exists_lifts_of_genus_ge_two (x : S.carrier) {ℓ : ℕ} (hℓ : Odd ℓ) {ζ : ℂˣ}
    (hζ : orderOf ζ = ℓ)
    [Module.Free (DualNumber ℂ) (SkeinAlgebra S.orientation (DualNumber ℂ) (dualUnit ζ))]
    (e : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) ≃ₐ[ℂ]
      coordinateRing (FundamentalGroup S.carrier x))
    (he : SkeinAlgebra.IsTraceHom x e.toAlgHom)
    (Ch : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ)
    (hCh : IsChebyshevThreading ℓ Ch) (hinj : Function.Injective Ch)
    (hrange : Ch.range = Subalgebra.center ℂ (SkeinAlgebra S.orientation ℂ ζ))
    (m : MaximalSpectrum (coordinateRing (FundamentalGroup S.carrier x)))
    (hm : ∃ ρ : FundamentalGroup S.carrier x →* SL(2, ℂ),
      IsIrreducible ρ ∧ m.asIdeal = RingHom.ker (evalPoint ρ)) {g : ℕ} (hg : 2 ≤ g)
    (h : IsSurfaceOfType g 0 S.carrier) :
    ∃ (n : ℕ) (δ : Fin n → Derivation ℤ (coordinateRing (FundamentalGroup S.carrier x))
        (coordinateRing (FundamentalGroup S.carrier x)))
      (D : Fin n → SkeinAlgebra S.orientation ℂ ζ →+ SkeinAlgebra S.orientation ℂ ζ)
      (y : Fin n → coordinateRing (FundamentalGroup S.carrier x)),
      (∀ i b a, D i (Ch (e.symm b) * a) = Ch (e.symm (δ i b)) * a + Ch (e.symm b) * D i a) ∧
      (∀ i a a', D i (a * a') = D i a * a' + a * D i a') ∧
      (∀ i, y i ∈ m.asIdeal) ∧
      ∀ a ∈ m.asIdeal, ∑ i, y i * δ i a - a ∈ m.asIdeal ^ 2 := by
  have hprim : IsPrimitiveRoot ((ζ : ℂ) ^ 4) ℓ :=
    (IsPrimitiveRoot.coe_units_iff.2 (hζ ▸ IsPrimitiveRoot.orderOf ζ)).pow_of_coprime 4
      (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hℓ))
  have hζℓ : (ζ : ℂ) ^ ℓ = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hζ, pow_orderOf_eq_one, Units.val_one]
  have : LocallyPathConnectedSpace S.carrier := locallyPathConnectedSpace_of_modelWithCorners (𝓡 2)
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨e₁, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S h
  let φ₀ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.carrier := e₁.symm
  let c : Path x (φ₀ (base g)) := PathConnectedSpace.somePath _ _
  let Φ : FundamentalGroup (Surface g) (base g) →* FundamentalGroup S.carrier x :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm).toMonoidHom.comp
      (FundamentalGroup.mapOfEq ⟨φ₀, φ₀.continuous⟩ rfl)
  have hΦ : Function.Bijective Φ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm).bijective.comp
      (bijective_mapOfEq_diffeomorph φ₀ rfl)
  obtain ⟨E⟩ := nonempty_mulEquiv_orientableWord S x h
  have : Group.FG (FundamentalGroup S.carrier x) :=
    Group.fg_of_surjective (f := E.symm.toMonoidHom.comp (PresentedGroup.mk _))
      (E.symm.surjective.comp (PresentedGroup.mk_surjective _))
  have : IsReduced (characterRing (FundamentalGroup S.carrier x)) :=
    Relator.isReduced_characterRing_of_surfaceGroup (.inr (.inl ⟨g, ⟨E⟩⟩))
  have : IsDomain (characterRing (FundamentalGroup S.carrier x)) :=
    isDomain_characterRing_of_free_or_orientableWord (.inr ⟨g, ⟨E⟩⟩)
  obtain ⟨ρ, hρ, hmρ⟩ := hm
  obtain ⟨n, k, ψ, hb, hgen⟩ := exists_finite_orbit_adjoin_eq_top g
  choose l hl using fun j => Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin g) by rw [Fintype.card_fin]; omega) (k j)
  have hφ : ∀ j, ((ψ j).trans φ₀) (base g) = φ₀ (base g) := fun j => congrArg φ₀ (hb j)
  have hcomp : ∀ j w, FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm
      (FundamentalGroup.mapOfEq ⟨(ψ j).trans φ₀, ((ψ j).trans φ₀).continuous⟩ (hφ j) w) =
      Φ (loopAction (ψ j) (hb j) w) := fun j w => by
    refine congrArg _ ?_
    simp only [loopAction, FundamentalGroup.mapOfEq_apply]
    induction w using Path.Homotopic.Quotient.ind with | mk γ => ?_
    rfl
  have hT : ∀ j, ∃ (δ : Derivation ℂ (coordinateRing (FundamentalGroup S.carrier x))
        (coordinateRing (FundamentalGroup S.carrier x)))
      (D : SkeinAlgebra S.orientation ℂ ζ →+ SkeinAlgebra S.orientation ℂ ζ) (κ : ℂ), κ ≠ 0 ∧
      (∀ b a, D (Ch (e.symm b) * a) = Ch (e.symm (δ b)) * a + Ch (e.symm b) * D a) ∧
      (∀ a a', D (a * a') = D a * a' + a * D a') ∧
      (∀ w ∈ nonDualSubgroup (fun i => Φ (loopAction (ψ j) (hb j) ((loops g).standard g (i, 0))))
          (fun i => Φ (loopAction (ψ j) (hb j) ((loops g).standard g (i, 1)))) (k j),
        δ (regularTraceFunction (FundamentalGroup S.carrier x) w) = 0) ∧
      δ (regularTraceFunction _ (Φ (loopAction (ψ j) (hb j) ((loops g).standard g (k j, 1))))) =
        κ • (regularTraceFunction (FundamentalGroup S.carrier x)
              (Φ (loopAction (ψ j) (hb j) ((loops g).standard g (k j, 1))) *
                Φ (loopAction (ψ j) (hb j) ((loops g).standard g (k j, 0)))) -
            regularTraceFunction (FundamentalGroup S.carrier x)
              (Φ (loopAction (ψ j) (hb j) ((loops g).standard g (k j, 1))) *
                (Φ (loopAction (ψ j) (hb j) ((loops g).standard g (k j, 0))))⁻¹)) := fun j => by
    have h := SkeinAlgebra.exists_twist_derivation hℓ.pos hprim hζℓ he hCh hinj hrange (k j)
      ((ψ j).trans φ₀) (hφ j) c
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hcomp j] at h
    exact h
  choose δ D κ hκ hs hmul hkill hval using hT
  obtain ⟨y, hy, hspan⟩ := exists_sum_mul_derivation_sub_mem_sq_of_twist
    (((isStandardSurfaceGenerators_loops g).map hΦ))
    (span_range_eq_top_of_isIrreducible hρ)
    (fun j => (isStandardSurfaceGenerators_loopAction (ψ j) (hb j)).map hΦ)
    (fun j => (hl j).symm) (adjoin_regularTraceFunction_map hΦ.2 hgen) δ hκ hkill hval
  exact ⟨n, fun j => (δ j).restrictScalars ℤ, D, y, hs, hmul, fun j => hmρ ▸ hy j,
    fun a ha => hmρ ▸ hspan a (hmρ ▸ ha)⟩

/-- At an odd root of unity derivations lift and span at every regular point of the character
variety of a connected closed surface. -/
theorem exists_lifts_of_regular (x : S.carrier) {ℓ : ℕ} (hℓ : Odd ℓ) {ζ : ℂˣ}
    (hζ : orderOf ζ = ℓ)
    [Module.Free (DualNumber ℂ) (SkeinAlgebra S.orientation (DualNumber ℂ) (dualUnit ζ))]
    (e : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) ≃ₐ[ℂ]
      coordinateRing (FundamentalGroup S.carrier x))
    (he : SkeinAlgebra.IsTraceHom x e.toAlgHom)
    (Ch : SkeinAlgebra S.orientation ℂ (1 : ℂˣ) →ₐ[ℂ] SkeinAlgebra S.orientation ℂ ζ)
    (hCh : IsChebyshevThreading ℓ Ch) (hinj : Function.Injective Ch)
    (hrange : Ch.range = Subalgebra.center ℂ (SkeinAlgebra S.orientation ℂ ζ))
    (m : MaximalSpectrum (coordinateRing (FundamentalGroup S.carrier x)))
    (hm : IsRegularLocalRing (Localization.AtPrime m.asIdeal)) :
    ∃ (n : ℕ) (δ : Fin n → Derivation ℤ (coordinateRing (FundamentalGroup S.carrier x))
        (coordinateRing (FundamentalGroup S.carrier x)))
      (D : Fin n → SkeinAlgebra S.orientation ℂ ζ →+ SkeinAlgebra S.orientation ℂ ζ)
      (y : Fin n → coordinateRing (FundamentalGroup S.carrier x)),
      (∀ i b a, D i (Ch (e.symm b) * a) = Ch (e.symm (δ i b)) * a + Ch (e.symm b) * D i a) ∧
      (∀ i a a', D i (a * a') = D i a * a' + a * D i a') ∧
      (∀ i, y i ∈ m.asIdeal) ∧
      ∀ a ∈ m.asIdeal, ∑ i, y i * δ i a - a ∈ m.asIdeal ^ 2 :=
  have : LocallyPathConnectedSpace S.carrier := locallyPathConnectedSpace_of_modelWithCorners (𝓡 2)
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  exists_lifts_of_two_le_genus S x hℓ.pos.ne' (hζ ▸ pow_orderOf_eq_one ζ) e Ch hCh m hm
    fun _ hg h => exists_lifts_of_genus_ge_two S x hℓ hζ e he Ch hCh hinj hrange m
      (exists_isIrreducible_of_isRegularLocalRing hg
        (nonempty_mulEquiv_orientableWord S x h).some m hm) hg h

end Canon

end
