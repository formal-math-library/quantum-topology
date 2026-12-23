import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Lemmas.Skein.Spin.GraphSign
import Canon.Other.Proofs.Lemmas.Skein.Spin.TwistedShadow
import Canon.Other.Proofs.Lemmas.Skein.Stacking
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDiscTrace
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Other.Proofs.Skein.TraceHom

/-!
# Skein algebras at opposite parameters and twisted trace homomorphisms

A sign of framed links that isotopy keeps, that flips at Kauffman triples, that is multiplicative
on disjoint unions and that trivial circles keep identifies the skein algebras at `A` and `-A`.
If on flat simple curves it is minus the sign of one spin structure at their velocities, a trace
homomorphism at `A = -1` gives one at `A = 1` for every spin structure.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}
  {ε : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) → ℤˣ}

namespace SkeinAlgebra

variable {R : Type*} [CommRing R]

/-- A flip sign is one on the empty link. -/
theorem flipSign_empty (hε : Skein.IsFlipSign (Skein.thickeningOrientation o) ε) :
    ε (FramedLink.emptyLink _ _) = 1 := by
  have hd : Disjoint (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)).image
      (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)).image :=
    Set.disjoint_left.2 fun _ hx _ => by
      obtain ⟨i, -, -⟩ := FramedLink.mem_image.1 hx
      exact i.elim0
  have hiso : ((FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)).union _ hd).IsIsotopic
      (FramedLink.emptyLink _ _) :=
    FramedLink.isIsotopic_of_band_eq (Equiv.refl (Fin 0)) fun i => i.elim0
  have h := hε.isotopic hiso
  rw [hε.union] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- A flip sign is multiplicative on stacks. -/
theorem flipSign_stack (hε : Skein.IsFlipSign (Skein.thickeningOrientation o) ε)
    (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    ε (L.stack K) = ε L * ε K := by
  have hmap : ∀ (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
      (f g : F × openUnitInterval → F × openUnitInterval) (_ : f = g) hf hi hd hg hgi hgd,
      L.map (J := I.prod 𝓘(ℝ)) (f := f) hf hi hd = L.map (J := I.prod 𝓘(ℝ)) (f := g) hg hgi hgd :=
          by
    rintro L f g rfl hf hi hd hg hgi hgd
    rfl
  rw [FramedLink.stack, hε.union, hmap L _ _ Skein.raise_eq_vmap _ _ _
      (Skein.Subinterval.contMDiff_vmap I _) (Skein.Subinterval.vmap_injective _)
      (Skein.Subinterval.injective_mfderiv_vmap I _),
    hmap K _ _ Skein.lower_eq_vmap _ _ _
      (Skein.Subinterval.contMDiff_vmap I _) (Skein.Subinterval.vmap_injective _)
      (Skein.Subinterval.injective_mfderiv_vmap I _),
    hε.isotopic (FramedLink.isIsotopic_map_vmap Skein.upperHalf L),
    hε.isotopic (FramedLink.isIsotopic_map_vmap Skein.lowerHalf K)]

/-- A flip sign that trivial circles keep gives an algebra homomorphism from the skein algebra at
one parameter to that at the opposite parameter, multiplying the class of a link by its sign. -/
theorem exists_signHom (hε : Skein.IsFlipSign (Skein.thickeningOrientation o) ε)
    (hcirc : ∀ L L', Skein.IsTrivialCircleExtension (Skein.thickeningOrientation o) L L' →
      ε L' = ε L) {A B : Rˣ} (hAB : B = -A) :
    ∃ f : SkeinAlgebra o R A →ₐ[R] SkeinAlgebra o R B,
      ∀ L, f (mk o R A L) = ((ε L : ℤ) : R) • mk o R B L := by
  subst hAB
  let g : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R (-A) :=
    SkeinModule.lift (fun L => ((ε L : ℤ) : R) • mk o R (-A) L)
      (fun L L' h => by
        rw [hε.isotopic (.rel _ _ h), mk_eq_of_isIsotopic o R (-A) (.rel _ _ h)])
      (fun L LA LB h => by
        obtain ⟨ha, hb⟩ := hε.flip h
        simp only [ha, hb, Units.val_neg, Int.cast_neg]
        have key : mk o R (-A) L =
            (↑(-A) : R) • mk o R (-A) LA + (↑(-A)⁻¹ : R) • mk o R (-A) LB :=
          SkeinModule.mk_kauffmanTriple h
        rw [key, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        simp only [Units.val_neg, inv_neg, mul_neg]
        rw [mul_comm (A : R), mul_comm (↑A⁻¹ : R)])
      (fun L L' h => by
        simp only [hcirc L L' h]
        have key : mk o R (-A) L' =
            -((↑(-A) : R) ^ 2 + (↑(-A)⁻¹ : R) ^ 2) • mk o R (-A) L :=
          SkeinModule.mk_trivialCircleExtension h
        rw [key, smul_smul, smul_smul, mul_comm]
        simp only [Units.val_neg, inv_neg, neg_sq])
  have hg : ∀ L, g (mk o R A L) = ((ε L : ℤ) : R) • mk o R (-A) L := SkeinModule.lift_mk _ _ _ _
  refine ⟨AlgHom.ofLinearMap g ?_ ?_, hg⟩
  · show g (mk o R A _) = _
    rw [hg, flipSign_empty hε, Units.val_one, Int.cast_one, one_smul]
    rfl
  · intro x y
    induction x using induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
    | hmk r L =>
    induction y using induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hmk s K =>
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, mk_mul_mk, hg, flipSign_stack hε,
        Units.val_mul, Int.cast_mul, smul_smul]
      ring_nf

/-- A flip sign that trivial circles keep identifies the skein algebras at opposite parameters. -/
theorem exists_signEquiv (hε : Skein.IsFlipSign (Skein.thickeningOrientation o) ε)
    (hcirc : ∀ L L', Skein.IsTrivialCircleExtension (Skein.thickeningOrientation o) L L' →
      ε L' = ε L) {A B : Rˣ} (hAB : B = -A) :
    ∃ e : SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra o R B,
      ∀ L, e (mk o R A L) = ((ε L : ℤ) : R) • mk o R B L := by
  obtain ⟨f, hf⟩ := exists_signHom hε hcirc hAB
  obtain ⟨g, hg⟩ := exists_signHom hε hcirc (show A = -B by rw [hAB, neg_neg])
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  all_goals
    refine AlgHom.ext fun x => ?_
    induction x using induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hmk r L =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_smul, hf, hg, smul_smul]
      rw [← mul_assoc, mul_assoc r, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, Int.cast_one, mul_one]

end SkeinAlgebra

namespace CharacterVariety

/-- A homomorphism to `{±1}` acts on the coordinate ring of the character variety, multiplying
each trace function by its value. -/
theorem exists_signTwistEquiv {G : Type*} [Group G] (α : G →* ℤˣ) :
    ∃ T : coordinateRing G ≃ₐ[ℂ] coordinateRing G, ∀ (g : G) (b : coordinateRing G),
      b.1 = traceFunction G g → (T b).1 = ((α g : ℤ) : ℂ) • traceFunction G g := by
  let τ : characterVariety G → characterVariety G :=
    fun χ => ⟨_, sign_mul_mem_characterVariety α χ⟩
  let c : (characterVariety G → ℂ) →ₐ[ℂ] (characterVariety G → ℂ) := AlgHom.pi fun χ =>
    Pi.evalAlgHom ℂ (fun _ : characterVariety G => ℂ) (τ χ)
  have hc : ∀ g, c (traceFunction G g) = ((α g : ℤ) : ℂ) • traceFunction G g := fun g => rfl
  have hmap : (coordinateRing G).map c ≤ coordinateRing G := by
    rw [coordinateRing, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    rw [hc]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self g)) _
  let T : coordinateRing G →ₐ[ℂ] coordinateRing G :=
    (c.comp (coordinateRing G).val).codRestrict _ fun b =>
      hmap ((Subalgebra.mem_map).2 (Exists.intro b.1 (And.intro b.2 rfl)))
  have hττ : ∀ χ, τ (τ χ) = χ := fun χ => Subtype.ext (funext fun g => by
    show _ * (_ * χ.1 g) = χ.1 g
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp)
  have hTT : T.comp T = AlgHom.id ℂ _ := AlgHom.ext fun b => Subtype.ext (funext fun χ => by
    show b.1 (τ (τ χ)) = b.1 χ
    rw [hττ])
  exact ⟨AlgEquiv.ofAlgHom T T hTT hTT, fun g b hb => (congrArg c hb).trans (hc g)⟩

end CharacterVariety

variable [T2Space F]

/-- A flip sign that is minus the sign of one spin structure on flat simple curves turns a trace
homomorphism at `A = -1` into a twisted one at `A = 1` for every spin structure. -/
theorem SkeinAlgebra.exists_algEquiv_isSpinTraceHom [PathConnectedSpace F]
    (hE : Module.finrank ℝ E = 2)
    (hε : Skein.IsFlipSign (Skein.thickeningOrientation o) ε)
    (hcirc : ∀ L L', Skein.IsTrivialCircleExtension (Skein.thickeningOrientation o) L L' →
      ε L' = ε L)
    {v₀ : NonzeroTangent I F} (σ₀ : SpinStructure v₀)
    (hσ : ∀ (γ : SimpleClosedCurve I F) (g : FundamentalGroup (NonzeroTangent I F) v₀),
      LoopRepresents γ.velocityLift g → ε γ.flatLift = -σ₀.sign g)
    {x : F} (e₀ : SkeinAlgebra o ℂ (-1 : ℂˣ) ≃ₐ[ℂ]
      CharacterVariety.coordinateRing (FundamentalGroup F x))
    (he₀ : ∀ (γ : SimpleClosedCurve I F) (g : FundamentalGroup F x), LoopRepresents γ g →
      (e₀ (γ.skein o ℂ (-1 : ℂˣ))).1 = -CharacterVariety.traceFunction _ g)
    (σ : SpinStructure v₀) :
    ∃ e : SkeinAlgebra o ℂ (1 : ℂˣ) ≃ₐ[ℂ] CharacterVariety.coordinateRing (FundamentalGroup F x),
      IsSpinTraceHom x σ e.toAlgHom := by
  obtain ⟨α, hα, -⟩ := σ₀.existsUnique_twist_eq hE σ
  subst hα
  let c := PathConnectedSpace.somePath x (NonzeroTangent.proj I F v₀)
  let αx : FundamentalGroup F x →* ℤˣ :=
    α.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath c).toMonoidHom
  obtain ⟨S, hS⟩ := exists_signEquiv (R := ℂ) hε hcirc (show (-1 : ℂˣ) = -1 from rfl)
  obtain ⟨T, hT⟩ := CharacterVariety.exists_signTwistEquiv αx
  refine ⟨(S.trans e₀).trans T, rfl, hE, fun γ g g' hg hg' => ?_⟩
  have hproj : LoopRepresents (γ : ℝ → F)
      (FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g') := by
    have h := Skein.TwicePuncturedDisc.loopRepresents_map (NonzeroTangent.proj I F) rfl hg'
    rwa [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h
  have hconj := (hg.mulEquivOfPath c).isConj hproj
  have hαx : αx g = α (FundamentalGroup.map (NonzeroTangent.proj I F) v₀ g') :=
    isConj_iff_eq.1 (α.map_isConj hconj)
  let b : CharacterVariety.coordinateRing (FundamentalGroup F x) :=
    ⟨CharacterVariety.traceFunction _ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩
  have hb : e₀ (γ.skein o ℂ (-1 : ℂˣ)) = -b := Subtype.ext (he₀ γ g hg)
  show (T (e₀ (S (mk o ℂ (1 : ℂˣ) γ.flatLift)))).1 = _
  rw [hS, map_smul, map_smul, show mk o ℂ (-1 : ℂˣ) γ.flatLift = γ.skein o ℂ (-1 : ℂˣ) from rfl,
    hb, map_neg, hσ γ g' hg']
  simp only [Units.val_neg, Int.cast_neg, neg_smul_neg, SetLike.val_smul, hT g b rfl, hαx,
    smul_smul, SpinStructure.twist, MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul,
    Int.cast_mul]

end Canon

end
