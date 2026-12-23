import Canon.Other.Proofs.Lemmas.Skein.LensBasis.CoreShift
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreAction
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreFilling
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.ShadowTransport
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TorusFibre
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Parallels

/-!
# Filling the core of a tube keeps a shadow

Let a non-zero functional on the skein module of the complement of the core of a positive tube
have the shadow `χ` along the restriction of a map `f`, and let `χ` not be `± 2` at the image of
the core. The functionals with that shadow are a module over the torus algebra in which the curves
threaded by `T_N` are scalars, so one of them satisfies the relations of the solid torus. It
descends to the manifold, and as every pair of links moves off the core it has the shadow `χ`
along `f` there.

## Main results

* `Canon.Skein.exists_hasShadowAlong_of_coreComplement`
-/

noncomputable section

open Set Function Polynomial Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}

namespace Skein

open SolidTorus (coreComplement coreUnion coreShift coreMove)

variable (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation o τ) {A : ℂˣ}
  {X : Type*} [TopologicalSpace X] {y₀ : X} {f : M → X} {N : ℕ}
  {χ : FundamentalGroup X y₀ → ℂ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A curve on the shell represents what its trace on the core does. -/
lemma loopRepresents_shell (hf : Continuous f) (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus)
    {g : FundamentalGroup X y₀} (hg : LoopRepresents (fun t => f (τ ((γ t).1, 0))) g) :
    LoopRepresents (fun t => f (coreShift hτ hi SolidTorus.isRadialProfile_tubeProfile
        (γ t, middleHeight) : coreComplement τ)) g := by
  let z : ℝ → Circle × ℂ := fun t =>
    SolidTorus.radialShift SolidTorus.tubeProfile (SolidTorus.shell (γ t, middleHeight))
  have hs : Continuous fun t => SolidTorus.shell (γ t, middleHeight) :=
    SolidTorus.contMDiff_shell.continuous.comp
      (γ.contMDiff_toFun.continuous.prodMk continuous_const)
  have hz : Continuous z := continuous_iff_continuousAt.2 fun t =>
    ((SolidTorus.contMDiffAt_radialShift SolidTorus.isRadialProfile_tubeProfile
      (SolidTorus.shell_snd_ne_zero _)).continuousAt).comp
      (f := fun t => SolidTorus.shell (γ t, middleHeight)) hs.continuousAt
  let F : C(ℝ × ℝ, X) := ⟨fun p => f (τ ((z p.2).1, (p.1 : ℂ) * (z p.2).2)),
    hf.comp (hτ.continuous.comp (by fun_prop))⟩
  have hper : ∀ t, z (t + 1) = z t := fun t => by simp only [z]; rw [γ.periodic]
  have := LoopRepresents.of_homotopy (H := F)
    (fun s t => by simp only [F, ContinuousMap.coe_mk, hper]) (g := g) (by
      rw [show (fun t => F (0, t)) = fun t => f (τ ((γ t).1, 0)) from funext fun t => by
        simp [F, z, SolidTorus.shell]]
      exact hg)
  convert this using 1
  funext t
  show f (τ (z t)) = f (τ ((z t).1, ((1 : ℝ) : ℂ) * (z t).2))
  simp

include ho in
/-- Next to the core the empty skein acts as the identity. -/
lemma coreUnion_one :
    coreUnion hτ hi ho ℂ A 1 = LinearMap.id := by
  refine SkeinModule.hom_ext fun L => ?_
  rw [SkeinAlgebra.one_eq_mk, LinearMap.id_apply, SolidTorus.coreUnion]
  change SkeinModule.union₂ ℂ A _ _ _ _ _ _ _ (SkeinModule.mk _ ℂ A _) _ = _
  rw [SkeinModule.union₂_mk]
  refine (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)).trans
    (mk_map_coreMove hτ hi ho (A := A) L)
  rw [FramedLink.support_union, FramedLink.support_map]
  simp [FramedLink.support, FramedLink.emptyLink]

/-- The skeins of the torus next to the core, as an action. -/
def coreAlgHom : SkeinAlgebra Torus.orientation ℂ A →ₐ[ℂ]
    Module.End ℂ (SkeinModule (o.restrict (coreComplement τ)) ℂ A) :=
  AlgHom.ofLinearMap (coreUnion hτ hi ho ℂ A) (coreUnion_one hτ hi ho) fun y z =>
    LinearMap.ext fun x => (SolidTorus.coreUnion_coreUnion hτ hi ho A y z x).symm

include hτ hi ho in
/-- A functional with a shadow off the core that descends to the manifold has the shadow there. -/
lemma hasShadowAlong_of_comp_map (hf : Continuous f) {G : SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    (hG : HasShadowAlong (f ∘ Subtype.val) N χ
      (G ∘ₗ SkeinModule.map ℂ A contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)))) :
    HasShadowAlong f N χ G := by
  intro L K hd hK g hg
  obtain ⟨δ, hδ, -, hshift⟩ := SolidTorus.exists_coreShift hτ hi fun q => (ho q).bijective
  obtain ⟨c, hc, hcL⟩ := SolidTorus.exists_parallel_notMem hτ hi (fun p => (ho p).bijective)
    (fun _ : Unit => L.union K hd) isOpen_ball ((nonempty_ball (x := (0 : ℂ))).2 hδ)
  rw [mem_ball_zero_iff] at hc
  obtain ⟨e, ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩, hec⟩ := hshift c hc
  -- the pair at the end of the isotopy
  have hΦi : ∀ s x, Injective (mfderiv I I (Φ s) x) := fun s x => by
    rw [← (Φ s).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((Φ s).mfderivToContinuousLinearEquiv (by simp) x).injective
  have hP := FramedLink.isSmoothFamily_map L (g := fun s => ⇑(Φ s)) hΦ
    (fun s => (Φ s).injective) hΦi
  have hQ := FramedLink.isSmoothFamily_map K (g := fun s => ⇑(Φ s)) hΦ
    (fun s => (Φ s).injective) hΦi
  have hP' : ∀ s, (hP.member s).image = Φ s '' L.image := fun s =>
    FramedLink.image_map _ (Φ s).contMDiff (Φ s).injective (hΦi s)
  have hQ' : ∀ s, (hQ.member s).image = Φ s '' K.image := fun s =>
    FramedLink.image_map _ (Φ s).contMDiff (Φ s).injective (hΦi s)
  have hPQ : ∀ s, Disjoint (hP.member s).image (hQ.member s).image := fun s => by
    rw [hP', hQ']
    exact (disjoint_image_iff (Φ s).injective).2 hd
  have hmem : ∀ x ∈ (L.union K hd).image, e x ∈ coreComplement τ := fun x hx =>
    (SolidTorus.mem_coreComplement hτ.continuous).2 fun ⟨u, hu⟩ => hcL () u (by
      replace hu : e (τ (u, c)) = e x := (hec u).trans hu
      rw [← hΦ1] at hu
      rwa [(Φ 1).injective hu])
  obtain ⟨L₀, hL₀⟩ := FramedLink.exists_map_subtypeVal_eq (hP.member 1) (coreComplement τ) (by
    rw [hP', hΦ1]; rintro _ ⟨x, hx, rfl⟩
    exact hmem x (by rw [FramedLink.image_union]; exact .inl hx))
  obtain ⟨K₀, hK₀⟩ := FramedLink.exists_map_subtypeVal_eq (hQ.member 1) (coreComplement τ) (by
    rw [hQ', hΦ1]; rintro _ ⟨x, hx, rfl⟩
    exact hmem x (by rw [FramedLink.image_union]; exact .inr hx))
  have hval := (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv
  specialize hL₀ Subtype.val_injective hval
  specialize hK₀ Subtype.val_injective hval
  have hd₀ : Disjoint L₀.image K₀.image := by
    have := hPQ 1
    rwa [← hL₀, ← hK₀, FramedLink.image_map, FramedLink.image_map,
      disjoint_image_iff Subtype.val_injective] at this
  have hK₀' : K₀.numComponents = 1 := (congrArg FramedLink.numComponents hK₀).trans hK
  -- the values
  have hzero : ∀ J : FramedLink I M,
      (FramedLink.isSmoothFamily_map J (g := fun s => ⇑(Φ s)) hΦ (fun s => (Φ s).injective)
        hΦi).member 0 = J := fun J => by
    obtain ⟨n, b, hb⟩ := J
    simp only [FramedLink.IsSmoothFamily.member,
      show ⇑(Φ 0) = id from funext hΦ0, tangentMap_id, id_eq]
  set T := Chebyshev.C ℂ (N : ℤ) with hT
  have hcongr : ∀ {P Q P' Q' : FramedLink I M}, P = P' → Q = Q' → ∀ (h) (h'),
      SkeinModule.threadBeside o A T P Q h = SkeinModule.threadBeside o A T P' Q' h' := by
    rintro _ _ _ _ rfl rfl _ _; rfl
  have hd₁ : Disjoint (L₀.map contMDiff_subtype_val Subtype.val_injective hval).image
      (K₀.map contMDiff_subtype_val Subtype.val_injective hval).image := by
    rw [hL₀, hK₀]; exact hPQ 1
  have hmove : SkeinModule.threadBeside o A T L K hd =
      SkeinModule.map ℂ A contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ))
        (SkeinModule.threadBeside (o.restrict (coreComplement τ)) A T L₀ K₀ hd₀) := by
    refine (hcongr (hzero L).symm (hzero K).symm hd (hPQ 0)).trans
      ((SkeinModule.threadBeside_eq_of_family T hP hQ hPQ 0 1).trans
        ((hcongr hL₀.symm hK₀.symm (hPQ 1) hd₁).trans ?_))
    exact SkeinModule.threadBeside_map T L₀ K₀ hd₀ _ _ _ hd₁
  have hL : SkeinModule.mk o ℂ A L = SkeinModule.map ℂ A contMDiff_subtype_val
      Subtype.val_injective (o.isOrientationPreserving_restrict (coreComplement τ))
      (SkeinModule.mk _ ℂ A L₀) := by
    rw [SkeinModule.map_mk, hL₀]
    exact (congrArg _ (hzero L).symm).trans (SkeinModule.mk_eq_mk_of_isIsotopic hP.isIsotopic)
  -- the moved knot
  have key : ∀ {J J' : FramedLink I M}, J = J' → ∀ h h', J.curve ⟨0, h⟩ = J'.curve ⟨0, h'⟩ := by
    rintro _ _ rfl _ _; rfl
  let F : C(ℝ × ℝ, X) := ⟨fun p => f (Φ p.1 (K.curve ⟨0, by omega⟩ p.2)),
    hf.comp (hΦ.continuous.comp (f := fun p : ℝ × ℝ => (p.1, K.curve ⟨0, by omega⟩ p.2))
      (continuous_fst.prodMk ((K.contMDiff_curve _).continuous.comp continuous_snd)))⟩
  have hg' := LoopRepresents.of_homotopy (H := F)
    (fun s t => congrArg (fun x => f (Φ s x)) (K.periodic_curve _ t)) (g := g) (by
      rw [show (fun t => F (0, t)) = f ∘ K.curve ⟨0, by omega⟩ from
        funext fun t => congrArg f (hΦ0 _)]
      exact hg)
  have hg₀ : LoopRepresents ((f ∘ Subtype.val) ∘ K₀.curve ⟨0, by omega⟩) g := by
    refine (congrArg (LoopRepresents · g) ?_).mp hg'
    exact (congrArg (f ∘ ·) (key hK₀ (show 0 < K₀.numComponents by omega)
      (show 0 < K.numComponents by omega))).symm
  rw [hmove, hL]
  exact hG L₀ K₀ hd₀ hK₀' g hg₀

include hτ hi ho in
/-- **Filling a core at which a character is not `± 2` keeps the shadow.** A non-zero functional
on the skein module of the complement of the core with the shadow `χ` along `f` gives one on the
manifold, at a root of unity of order `2 N` with `N ≥ 3` odd, provided `χ` is a character that is
not `± 2` at the image of the core. -/
theorem exists_hasShadowAlong_of_coreComplement (hN : Odd N) (h3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * N))
    (hf : Continuous f) (hχ : χ ∈ CharacterVariety.characterVariety (FundamentalGroup X y₀))
    {g : FundamentalGroup X y₀}
    (hg : LoopRepresents (f ∘ fun t => τ (Circle.exp (2 * Real.pi * t), 0)) g)
    (hg2 : χ g ^ 2 ≠ 4) {φ : SkeinModule (o.restrict (coreComplement τ)) ℂ A →ₗ[ℂ] ℂ}
    (hφ0 : φ ≠ 0) (hφ : HasShadowAlong (f ∘ Subtype.val) N χ φ) :
    ∃ ψ : SkeinModule o ℂ A →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ HasShadowAlong f N χ ψ := by
  let P : Submodule ℂ (SkeinModule (o.restrict (coreComplement τ)) ℂ A →ₗ[ℂ] ℂ) :=
    { carrier := {φ | HasShadowAlong (f ∘ Subtype.val) N χ φ}
      add_mem' := fun {a b} ha hb L K hd hK g hg => by
        simp only [LinearMap.add_apply, ha L K hd hK g hg, hb L K hd hK g hg, mul_add]
      zero_mem' := fun L K hd hK g hg => by simp
      smul_mem' := fun r a ha L K hd hK g hg => by
        simp only [LinearMap.smul_apply, ha L K hd hK g hg, smul_eq_mul]; ring }
  have hP : ∀ φ, φ ∈ P ↔ HasShadowAlong (f ∘ Subtype.val) N χ φ := fun _ => Iff.rfl
  -- the values of the threaded curves
  have hcurve : ∀ (p q : ℤ) (h : IsCoprime p q), ∀ g' : FundamentalGroup X y₀,
      LoopRepresents (fun t => f (τ ((Torus.curve 1 p q h t).1, 0))) g' →
      ∀ φ ∈ P, φ ∘ₗ coreUnion hτ hi ho ℂ A (Torus.threaded A ((N : ℤ) * p) ((N : ℤ) * q)) =
        -χ g' • φ := by
    intro p q h g' hg' φ hφ
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, Torus.threaded_multiple A p q h N hN.pos,
      Torus.threaded_of_isCoprime A p q h]
    exact ((hP φ).1 hφ).apply_coreUnion_aeval hτ hi ho _
      (loopRepresents_shell hτ hi hf _ hg') x
  have hline : ∀ (p q : ℤ) (h : IsCoprime p q) t,
      (Torus.curve 1 p q h t).1 = Circle.exp (2 * Real.pi * p * t) := fun p q h t => by
    show (1 : Circle) * _ = _
    rw [one_mul]
  have hcore : ∀ (q : ℤ) (h : IsCoprime 1 q),
      LoopRepresents (fun t => f (τ ((Torus.curve 1 1 q h t).1, 0))) g := fun q h => by
    simpa [hline, comp_def] using hg
  obtain ⟨e, he, hone⟩ : ∃ e : FundamentalGroup X y₀,
      χ e = 2 ∧ LoopRepresents (fun _ : ℝ => f (τ (1, 0))) e := by
    obtain ⟨ρ, rfl⟩ := hχ
    obtain ⟨-, p, -, -⟩ := hg
    refine ⟨1, ?_, Path.refl _, p.cast rfl (by simp), fun _ => rfl, ?_⟩
    · show ((ρ 1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace = 2
      rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
      norm_num
    show FundamentalGroup.fromPath _ = FundamentalGroup.fromPath _
    congr 1
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rfl
  have hm : ∀ φ ∈ P, φ ∘ₗ coreUnion hτ hi ho ℂ A (Torus.threaded A 0 N) = -(2 : ℂ) • φ := by
    intro φ hφ
    simpa [he] using hcurve 0 1 isCoprime_one_right e (by simpa [hline] using hone) φ hφ
  have hlon : ∀ φ ∈ P, φ ∘ₗ coreUnion hτ hi ho ℂ A (Torus.threaded A N 0) = -χ g • φ := by
    intro φ hφ
    simpa using hcurve 1 0 isCoprime_one_left g (hcore 0 _) φ hφ
  have hdiag : ∀ φ ∈ P, φ ∘ₗ coreUnion hτ hi ho ℂ A (Torus.threaded A N N) = -χ g • φ := by
    intro φ hφ
    simpa using hcurve 1 1 isCoprime_one_left g (hcore 1 _) φ hφ
  obtain ⟨ψ, hψ, hψ0, h1, h2⟩ := Torus.exists_functional_fillingRelations hN hA
    (coreAlgHom hτ hi ho) P ((Submodule.ne_bot_iff _).2 ⟨φ, (hP φ).2 hφ, hφ0⟩)
    (fun φ hφ y => (hP _).2 (((hP φ).1 hφ).comp_coreUnion hτ hi ho
      (hf.comp continuous_subtype_val) y)) hg2 hm hlon hdiag
  obtain ⟨G, hG⟩ := SolidTorus.exists_extension_of_filling hτ hi ho ψ
    (sub_ne_zero.2 (hA.pow_ne_one_of_pos_of_lt (by norm_num) (by omega))).isUnit
    (fun x => (h1 x).trans (by simp)) (fun x => (h2 x).trans (by simp; rfl))
  refine ⟨G, fun h0 => hψ0 ?_, hasShadowAlong_of_comp_map hτ hi ho hf ?_⟩
  · rw [← hG, h0, LinearMap.zero_comp]
  · rw [hG]
    exact hψ

end Skein

end Canon
