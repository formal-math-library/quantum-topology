/-
Tests for the two-form of Atiyah, Bott and Goldman on a manifold of classes of representations.
-/
import Canon.Geometry.Manifold.FlatConnection.AtiyahBottGoldmanForm
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Goldman.LiouvilleMeasure.Sanity
import Canon.Goldman.TangentIdentification.Sanity
import Canon.Lemmas.FurtherTheory.Goldman.VelocityCocycle
import Canon.Lemmas.Goldman.Parabolic.FundamentalCycle
import Canon.Lemmas.Goldman.Symplectic.QuotientSection
import Canon.Lemmas.StatementNotions.PairingForm.QuarterTurn
import Canon.Lemmas.StatementNotions.PairingForm.ScaledLogs
import Canon.Manifold.FundamentalCycle.Sanity
import Canon.StatementNotions.PairingForm

/-!
# Tests for `StatementNotions.IsPairingForm`

* The source's description: where the tangent spaces of the quotient are first cohomology, the form
  is the cup product of cohomology classes on the fundamental class.
* There is at most one form; it does not depend on the choice of the manifold; one cycle of the
  fundamental class is enough; the opposite orientation has the opposite form.
* For a compact connected group with finite centre there is exactly one form, and it is symplectic.
* In a smooth family the form is the cup product of the velocities.  So its density is that of the
  Liouville measure, and the form of `Goldman.IsAtiyahBottGoldmanForm` is its pullback.
* The flat torus and the multiplicative group of the reals: the form is `m (1, 1) dx ∧ dy` in the
  logarithms of the values at the coordinate loops, and `exp (-x)` times that in the coordinates
  `(x, exp x * y)`.  A single representation is not open, so it has no form, and the form zero on
  the Lie algebra is degenerate, so it gives none.
* The flat torus and quarter turns of the plane, which act on the coefficients: the form is zero.
* The plane is not closed, so it has no form.
-/

noncomputable section

namespace StatementNotions.PairingFormSanity

open Goldman groupCohomology
open scoped Manifold ContDiff Topology

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {x : S} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] [T2Space M] {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)} {p : U → M}
  {Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) ≃ₗ[ℝ] TangentSpace J (p φ)}
  {m : LieGroup.OrthogonalStructure I G} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {w : (y : M) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The first variation of a curve is a cocycle, whose class is the velocity of its image. -/
theorem exists_cocycle_of_curve (h : IsTangentIdentification I J U p Θ) {φ : U} {a : ℝ → U}
    (ha : a 0 = φ) (hs : IsSmoothCurve I fun t => (a t).1) :
    ∃ z : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)),
      (z : (FundamentalGroup S x)ᵐᵒᵖ → GroupLieAlgebra I G) = velocity I (fun t => (a t).1) ∧
        @id F (mfderiv 𝓘(ℝ, ℝ) J (p ∘ a) 0 (1 : ℝ)) = @id F (Θ φ (H1π _ z)) := by
  subst ha
  obtain ⟨z, hz, hd⟩ := h.exists_cocycle a hs.contMDiffAt
  refine ⟨z, funext hz, ?_⟩
  rw [hd.mfderiv]
  exact one_smul ℝ _

/-- **The source's description.**  Where the tangent spaces are first cohomology, the form is the
cup product of cohomology classes on the fundamental class, with `m` as pairing of the
coefficients. -/
theorem isPairingForm_iff {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (h : IsTangentIdentification I J U p Θ) :
    IsPairingForm I J oS m.form p w ↔ ∀ c, IsFundamentalGroupCycle oS x c →
      ∀ (φ : U) (u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ.1))),
        w (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] = cupPairing I m.form φ.1 c u v := by
  refine ⟨fun hw c hc φ u v => ?_, fun hw =>
    ⟨⟨g, hS⟩, ⟨m, rfl⟩, h.isSmoothQuotient, fun c hc φ a b ha hb hsa hsb => ?_⟩⟩
  · have key : ∀ z : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)),
        ∃ a : ℝ → U, a 0 = φ ∧ IsSmoothCurve I (fun t => (a t).1) ∧
          (z : (FundamentalGroup S x)ᵐᵒᵖ → GroupLieAlgebra I G) =
            velocity I (fun t => (a t).1) := fun z => by
      obtain ⟨a, hs, ha, hv⟩ := (h.isSmoothQuotient.isSmoothPoint φ.1 φ.2).exists_isSmoothCurve
        h.isSmoothQuotient.isOpen φ.2 (u := fun γ => z γ) fun g k =>
          ((mem_cocycles₁_iff (A := Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) z).1
            z.2 g k).trans (add_comm _ _)
      exact ⟨a, Subtype.ext ha, hs, funext hv⟩
    obtain ⟨a, ha, hsa, hu⟩ := key u
    obtain ⟨b, hb, hsb, hv⟩ := key v
    obtain ⟨u', hu', hda⟩ := exists_cocycle_of_curve h ha hsa
    obtain ⟨v', hv', hdb⟩ := exists_cocycle_of_curve h hb hsb
    obtain rfl : u' = u := Subtype.ext (hu'.trans hu.symm)
    obtain rfl : v' = v := Subtype.ext (hv'.trans hv.symm)
    rw [hu, hv, ← hw.apply_eq c hc φ a b ha hb hsa hsb]
    exact congrArg₂ (fun X Y : F => w (p φ) ![X, Y]) hda.symm hdb.symm
  · obtain ⟨u, hu, hda⟩ := exists_cocycle_of_curve h ha hsa
    obtain ⟨v, hv, hdb⟩ := exists_cocycle_of_curve h hb hsb
    rw [← hu, ← hv, ← hw c hc φ u v]
    exact congrArg₂ (fun X Y : F => w (p φ) ![X, Y]) hda hdb

/-- **One cycle is enough**: all cycles that represent the fundamental class give the same value. -/
theorem isPairingForm_of_cycle {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hp : IsSmoothQuotient I J U p)
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle oS x c)
    (h : ∀ (φ : U) (a b : ℝ → U), a 0 = φ → b 0 = φ → IsSmoothCurve I (fun t => (a t).1) →
      IsSmoothCurve I (fun t => (b t).1) →
        w (p φ) ![mfderiv 𝓘(ℝ, ℝ) J (p ∘ a) 0 (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) J (p ∘ b) 0 (1 : ℝ)] =
          cupPairing I m.form φ.1 c (velocity I fun t => (a t).1)
            (velocity I fun t => (b t).1)) :
    IsPairingForm I J oS m.form p w := by
  refine ⟨⟨g, hS⟩, ⟨m, rfl⟩, hp, fun c' hc' φ a b ha hb hsa hsb =>
    (h φ a b ha hb hsa hsb).trans ?_⟩
  have := hS.compactSpace
  have := hS.t2Space
  have hu := FurtherTheory.velocity_mul hsa.contMDiffAt
  have hv := FurtherTheory.velocity_mul hsb.contMDiffAt
  rw [ha] at hu
  rw [hb] at hv
  set u := velocity I fun t => (a t).1
  set v := velocity I fun t => (b t).1
  have hm (k : G) (X Y : GroupLieAlgebra I G) : m.form (LieGroup.adRepresentation I G k X)
      (LieGroup.adRepresentation I G k Y) = m.form X Y := m.adjoint_invariant k X Y
  have hu1 : u 1 = 0 := by
    have h1 := hu 1 1
    rw [mul_one, map_one, map_one, Module.End.one_apply] at h1
    exact left_eq_add.1 h1
  exact hc.linearCombination_congr hc'
    (f := fun a b => m.form (u a) (LieGroup.adRepresentation I G (φ.1 a) (v b)))
    (fun a b d => by
      simp only [hu, hv, map_add, map_mul, Module.End.mul_apply, LinearMap.add_apply, hm]
      abel) (by rw [hu1, map_zero, LinearMap.zero_apply])

/-- The fundamental cycles of the opposite orientation. -/
theorem isFundamentalGroupCycle_neg
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle (-oS) x c) : IsFundamentalGroupCycle oS x (-c) := by
  obtain ⟨z, q, hz, hb⟩ := hc
  refine ⟨-z, q, Manifold.isFundamentalCycle_neg_iff.1 hz, ?_⟩
  have h := Submodule.neg_mem _ hb
  convert h using 1
  refine (congrArg (-c - ·) (map_neg (Finsupp.mapDomain.addMonoidHom _) z)).trans ?_
  exact neg_sub_neg c _ |>.trans (neg_sub c _).symm

/-- **The opposite orientation has the opposite form.** -/
theorem isPairingForm_neg (h : IsPairingForm I J oS B p w) : IsPairingForm I J (-oS) B p (-w) :=
  ⟨h.isClosedSurface, h.isOrthogonalStructure, h.isSmoothQuotient,
    fun c hc φ a b ha hb hsa hsb => by
    have h1 := h.apply_eq _ (isFundamentalGroupCycle_neg hc) φ a b ha hb hsa hsb
    refine (congrArg Neg.neg h1).trans ?_
    simp [cupPairing, Finsupp.sum]⟩

end General

section Unique

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type} [TopologicalSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {oS : Manifold.Orientation (𝓡 2) S} {x : S} {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
  {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)} {p : U → M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- Every tangent vector of a smooth quotient is the velocity of the image of a curve of
representations. -/
theorem exists_curve_velocity (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) (φ : U)
    (X : TangentSpace (𝓡 d) (p φ)) :
    ∃ a : ℝ → U, a 0 = φ ∧ IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) ∧
      @id (EuclideanSpace ℝ (Fin d)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 (1 : ℝ)) = X := by
  obtain ⟨n, V, ψ, x, hψ, rfl⟩ := hp.exists_parametrization_through φ
  obtain ⟨ρ, hρ, hsm, hps, hd⟩ := hp.exists_total hψ x
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin n), projDeriv p ψ x v = X :=
    (hp.submersion n V ψ hψ).2 x X
  have hl : ContDiff ℝ ∞ fun t : ℝ => x.1 + t • v :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0 : x.1 + (0 : ℝ) • v = x.1 := by simp
  refine ⟨fun t => ρ (x.1 + t • v), by simp [hρ x], ⟨(fun t : ℝ => x.1 + t • v) ⁻¹' V,
    hl.continuous.continuousAt.preimage_mem_nhds (V.isOpen.mem_nhds (by simp)),
    fun γ t ht => ?_⟩, ?_⟩
  · exact ((hsm γ ⟨_, ht⟩).comp t hl.contMDiff.contMDiffAt).contMDiffWithinAt
  · have hm : MDifferentiableAt (𝓡 n) (𝓡 d) (fun w => p (ρ w)) (x.1 + (0 : ℝ) • v) := by
      rw [h0]
      exact hps.mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply (I' := 𝓡 n) (I'' := 𝓡 d) (0 : ℝ) (g := fun w => p (ρ w))
      (f := fun t : ℝ => x.1 + t • v) hm (hl.contMDiff.mdifferentiable (by simp) 0) (1 : ℝ)
    refine h1.trans ?_
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => x.1 + t • v) 0 (1 : ℝ) = v := by
      rw [mfderiv_eq_fderiv]
      have : HasDerivAt (fun t : ℝ => x.1 + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.1
      exact this.deriv
    rw [h2, h0]
    exact (DFunLike.congr_fun hd v).trans hv

/-- There is at most one form. -/
theorem isPairingForm_unique {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    {w w' : (y : M) → TangentSpace (𝓡 d) y [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B p w) (h' : IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS B p w') :
    w = w' := by
  obtain ⟨g, hS⟩ := h.isClosedSurface
  obtain ⟨c, hc⟩ := exists_isFundamentalGroupCycle oS (x := x) hS
  funext y
  obtain ⟨φ, rfl⟩ := h.isSmoothQuotient.surjective y
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨a, ha, hsa, hva⟩ := exists_curve_velocity h.isSmoothQuotient φ (v 0)
  obtain ⟨b, hb, hsb, hvb⟩ := exists_curve_velocity h.isSmoothQuotient φ (v 1)
  have key : v = ![mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 (1 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ b) 0 (1 : ℝ)] := funext fun i => by
    fin_cases i
    · exact hva.symm
    · exact hvb.symm
  rw [key]
  exact (h.apply_eq c hc φ a b ha hb hsa hsb).trans (h'.apply_eq c hc φ a b ha hb hsa hsb).symm

end Unique

section Transport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {x : S} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M M' : Type} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] [T2Space M] [TopologicalSpace M'] [ChartedSpace K M'] [IsManifold J ∞ M']
  [T2Space M'] {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)} {p : U → M}
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {w : (y : M) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- A diffeomorphism carries a smooth quotient to a smooth quotient. -/
theorem isSmoothQuotient_comp (f : M ≃ₘ⟮J, J⟯ M') (h : IsSmoothQuotient I J U p) :
    IsSmoothQuotient I J U (f ∘ p) where
  isOpen := h.isOpen
  conj_mem := h.conj_mem
  isSmoothPoint := h.isSmoothPoint
  surjective := f.surjective.comp h.surjective
  eq_iff φ φ' := (f.injective.eq_iff).trans (h.eq_iff φ φ')
  submersion n V ψ hψ := by
    have h1 := h.submersion n V ψ hψ
    refine ⟨f.contMDiff.comp h1.1, fun x => ?_⟩
    rw [Function.comp_assoc, mfderiv_comp x (f.contMDiff.mdifferentiable (by simp) _)
      (h1.1.mdifferentiable (by simp) x)]
    exact (f.mfderivToContinuousLinearEquiv (by simp) _).surjective.comp (h1.2 x)

/-- **The choice of the manifold does not matter**: a diffeomorphism carries the form to the
form. -/
theorem isPairingForm_comp (f : M ≃ₘ⟮J, J⟯ M') (h : IsPairingForm I J oS B p w) :
    IsPairingForm I J oS B (f ∘ p) fun y =>
      (w (f.symm y)).compContinuousLinearMap (mfderiv J J f.symm y) := by
  have hf : ∀ y, MDifferentiableAt J J f y := f.contMDiff.mdifferentiable (by simp)
  have hf' : ∀ y, MDifferentiableAt J J f.symm y := f.symm.contMDiff.mdifferentiable (by simp)
  have key : ∀ a : ℝ → U, @id F (mfderiv J J f.symm (f (p (a 0)))
      (mfderiv 𝓘(ℝ, ℝ) J (f ∘ p ∘ a) 0 (1 : ℝ))) = @id F (mfderiv 𝓘(ℝ, ℝ) J (p ∘ a) 0 (1 : ℝ)) :=
    fun a => by
    have he : f.symm ∘ f ∘ p ∘ a = p ∘ a := funext fun t => f.symm_apply_apply _
    by_cases hd : MDifferentiableAt 𝓘(ℝ, ℝ) J (p ∘ a) 0
    · have h1 := mfderiv_comp_apply (0 : ℝ) (g := f.symm) (f := f ∘ p ∘ a) (hf' _)
        ((hf _).comp (0 : ℝ) hd) (1 : ℝ)
      rw [he] at h1
      exact h1.symm
    · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) J (f ∘ p ∘ a) 0 := fun h' => hd (by
        rw [← he]
        exact (hf' _).comp (0 : ℝ) h')
      rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd']
      exact map_zero _
  refine ⟨h.isClosedSurface, h.isOrthogonalStructure, isSmoothQuotient_comp f h.isSmoothQuotient,
    fun c hc φ a b ha hb hsa hsb => ?_⟩
  rw [← h.apply_eq c hc φ a b ha hb hsa hsb]
  have hka := key a
  have hkb := key b
  rw [ha] at hka
  rw [hb] at hkb
  let W : M → F [⋀^Fin 2]→L[ℝ] ℝ := w
  refine Eq.trans ?_ ((congrArg₂ (fun X Y : F => W (f.symm (f (p φ))) ![X, Y]) hka hkb).trans
    (congrArg (fun y => W y ![@id F (mfderiv 𝓘(ℝ, ℝ) J (p ∘ a) 0 (1 : ℝ)),
      @id F (mfderiv 𝓘(ℝ, ℝ) J (p ∘ b) 0 (1 : ℝ))]) (f.symm_apply_apply _)))
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg (W (f.symm (f (p φ)))) (funext fun i => by fin_cases i <;> rfl)

end Transport

section Surface

open LieGroup.ChartCalculus

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
  (hS : Surface.IsOfType S g 0 0) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Finite (Subgroup.center G)] (m : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G)

include hS in
/-- **The source's form.**  For a closed oriented surface and a compact connected group with finite
centre the classes of representations with central centraliser form a manifold with exactly one
such form, and it is symplectic. -/
theorem exists_isPairingForm_surface (hg : 1 ≤ g) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin ((2 * g - 2) * Module.finrank ℝ E))) M)
      (_ : IsManifold (𝓡 ((2 * g - 2) * Module.finrank ℝ E)) ∞ M)
      (p : centralLocus (FundamentalGroup S x)ᵐᵒᵖ G → M)
      (σ : SymplecticForm (𝓡 ((2 * g - 2) * Module.finrank ℝ E)) M),
      ∀ w, IsPairingForm 𝓘(ℝ, E) (𝓡 ((2 * g - 2) * Module.finrank ℝ E)) oS m.form p w ↔
        w = σ.toFun := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := m.form
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ Bl)
  have hB : ∀ (k : G) (a b : E),
      Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b := fun k a b =>
    (congrArg₂ (fun s t : E => Bl s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (m.adjoint_invariant k a b)
  have hsym : ∀ a b : E, Bc a b = Bc b a := fun a b => m.isSymm.eq a b
  have hnd : ∀ a : E, (∀ b, Bc a b = 0) → a = 0 := m.nondegenerate.1
  obtain ⟨c₀, hc₀⟩ := exists_isFundamentalGroupCycle oS (x := x) hS
  obtain ⟨r, hr, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS hg e
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨⟨M, i₁, i₂, i₃, i₄, p, hp⟩, -⟩ :=
    exists_isSmoothQuotient_centralLocus e Bc hB hsym hnd rfl
  have hlc : ∀ (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ)
      (f : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ → ℝ),
      Finsupp.linearCombination ℤ f c = ∑ ab ∈ c.support, (c ab : ℝ) * f ab := fun c f => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  choose Θ hΘ using fun φ => hp.exists_linearEquiv_H1 e Bc hB hsym hnd centralLocus_subset_minimal φ
  obtain ⟨σ, hσ, hσv⟩ := hp.exists_symplecticOver Θ hΘ e Bc hB hsym hnd centralLocus_subset_minimal
    (fun h => (hlc _ _).symm.trans (hc₀.linearCombination_coboundary oS hS h)) hr
    fun f hf h1 => (hlc _ fun ab => f ab.1 ab.2).symm.trans (hval c₀ hc₀ f hf h1)
  refine ⟨M, i₁, i₂, i₃, i₄, p, ⟨σ, hσ.1, hσ.2, hσ.3⟩, fun w => ?_⟩
  suffices h : IsPairingForm 𝓘(ℝ, E) (𝓡 _) oS m.form p σ from
    ⟨fun hw => isPairingForm_unique hw h, fun hw => hw ▸ h⟩
  refine ⟨⟨g, hS⟩, ⟨m, rfl⟩, hp, fun c hc φ a b ha hb hsa hsb => ?_⟩
  obtain ⟨u, hu, hda⟩ := hΘ φ a 0 hsa.contMDiffAt ha (1 : ℝ)
  obtain ⟨v, hv, hdb⟩ := hΘ φ b 0 hsb.contMDiffAt hb (1 : ℝ)
  have hu' : (u : (FundamentalGroup S x)ᵐᵒᵖ → GroupLieAlgebra 𝓘(ℝ, E) G) =
      velocity 𝓘(ℝ, E) fun t => (a t).1 := funext fun γ =>
    (hu γ).trans (velocity_eq_rightLogDeriv (c := fun t => (a t).1) γ (hsa.contMDiffAt γ)).symm
  have hv' : (v : (FundamentalGroup S x)ᵐᵒᵖ → GroupLieAlgebra 𝓘(ℝ, E) G) =
      velocity 𝓘(ℝ, E) fun t => (b t).1 := funext fun γ =>
    (hv γ).trans (velocity_eq_rightLogDeriv (c := fun t => (b t).1) γ (hsb.contMDiffAt γ)).symm
  rw [← hu', ← hv']
  refine (congrArg₂ (fun X Y : EuclideanSpace ℝ (Fin ((2 * g - 2) * Module.finrank ℝ E)) =>
    σ (p φ) ![X, Y]) hda hdb).trans ((hσv φ u v).trans ?_)
  rw [cupPairing_eq_cupSum m.form Bc (fun _ _ => rfl)]
  let f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ := fun a b =>
    Bc (cocycleValues φ.1 u a) (chartAd 𝓘(ℝ, E) (φ.1 a) (cocycleValues φ.1 v b))
  have hf : ∀ a b k, f b k + f a (b * k) = f (a * b) k + f a b :=
    cup_cocycle hB (cocycleValues_mul u) (cocycleValues_mul v)
  have hf1 : f 1 1 = 0 := by
    show Bc (cocycleValues φ.1 u 1) _ = 0
    rw [adCocycle_one (cocycleValues_mul u), map_zero]
    rfl
  exact ((hlc c₀ fun ab => f ab.1 ab.2).symm.trans ((hval c₀ hc₀ f hf hf1).trans
    (hval c hc f hf hf1).symm)).trans (hlc c _)

end Surface

section Family

variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {s : S} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] [T2Space M] {U : Set ((FundamentalGroup S s)ᵐᵒᵖ →* G)} {p : U → M}
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {c : (FundamentalGroup S s)ᵐᵒᵖ × (FundamentalGroup S s)ᵐᵒᵖ →₀ ℤ}
  {w : (y : M) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ} {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {ρ : P → U}

/-- On a smooth family of representations the form is the cup product of the velocities of the
family. -/
theorem apply_family (h : IsPairingForm I J oS B p w) (hc : IsFundamentalGroupCycle oS s c)
    (hρ : ∀ γ, ContMDiff 𝓘(ℝ, P) I ∞ fun y => (ρ y).1 γ) {x : P}
    (hd : MDifferentiableAt 𝓘(ℝ, P) J (p ∘ ρ) x) (X Y : P) :
    w (p (ρ x)) ![mfderiv 𝓘(ℝ, P) J (p ∘ ρ) x X, mfderiv 𝓘(ℝ, P) J (p ∘ ρ) x Y] =
      cupPairing I B (ρ x).1 c (velocity I fun t : ℝ => (ρ (x + t • X)).1)
        (velocity I fun t : ℝ => (ρ (x + t • Y)).1) := by
  have hl : ∀ X : P, ContDiff ℝ ∞ fun t : ℝ => x + t • X := fun X =>
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0 : ∀ X : P, x + (0 : ℝ) • X = x := fun X => by simp
  have hv : ∀ X : P, @id F (mfderiv 𝓘(ℝ, ℝ) J (p ∘ fun t : ℝ => ρ (x + t • X)) 0 (1 : ℝ)) =
      @id F (mfderiv 𝓘(ℝ, P) J (p ∘ ρ) x X) := fun X => by
    have h1 := mfderiv_comp_apply (I' := 𝓘(ℝ, P)) (I'' := J) (0 : ℝ) (g := p ∘ ρ)
      (f := fun t : ℝ => x + t • X) (by rw [h0]; exact hd)
      ((hl X).contMDiff.mdifferentiable (by simp) 0) (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => x + t • X) X 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add x
    rw [h0, mfderiv_eq_fderiv] at h1
    exact h1.trans (congrArg (fun Z : P => mfderiv 𝓘(ℝ, P) J (p ∘ ρ) x Z) h2.deriv)
  have hs : ∀ X : P, IsSmoothCurve I fun t : ℝ => (ρ (x + t • X)).1 := fun X =>
    ⟨Set.univ, Filter.univ_mem, fun γ => ((hρ γ).comp (hl X).contMDiff).contMDiffOn⟩
  rw [← h.apply_eq c hc (ρ x) (fun t => ρ (x + t • X)) (fun t => ρ (x + t • Y)) (by rw [h0])
    (by rw [h0]) (hs X) (hs Y)]
  exact (congrArg₂ (fun X Y : F => w (p (ρ x)) ![X, Y]) (hv X) (hv Y)).symm

/-- **The Liouville measure.**  Its density in a smooth family is that of the form. -/
theorem pairingDensity_eq_form {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → U}
    (h : IsPairingForm I J oS B p w) (hc : IsFundamentalGroupCycle oS s c)
    (hρ : ∀ γ, ContMDiff (𝓡 n) I ∞ fun y => (ρ y).1 γ)
    {x : EuclideanSpace ℝ (Fin n)} (hd : MDifferentiableAt (𝓡 n) J (p ∘ ρ) x) :
    pairingDensity I B c (fun y => (ρ y).1) x = Real.sqrt |(Matrix.of fun i j : Fin n =>
      w (p (ρ x)) ![mfderiv (𝓡 n) J (p ∘ ρ) x (EuclideanSpace.single i (1 : ℝ)),
        mfderiv (𝓡 n) J (p ∘ ρ) x (EuclideanSpace.single j (1 : ℝ))]).det| := by
  simp only [apply_family h hc hρ hd]
  rfl

/-- **The form of a family of holonomies.**  For a closed surface the form that
`Goldman.IsAtiyahBottGoldmanForm` attaches to a smooth family of representations is the pullback of
the form on the quotient. -/
theorem atiyahBottGoldmanForm_eq [FiniteDimensional ℝ E] {m : LieGroup.OrthogonalStructure I G}
    {g : ℕ}
    {a b : Fin g → (FundamentalGroup S s)ᵐᵒᵖ} {ℓ : Fin 0 → (FundamentalGroup S s)ᵐᵒᵖ}
    {β : (y : P) → TangentSpace 𝓘(ℝ, P) y [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsPairingForm I J oS m.form p w) (hc : IsFundamentalGroupCycle oS s c)
    (hβ : IsAtiyahBottGoldmanForm I 𝓘(ℝ, P) m a b ℓ c (fun y => (ρ y).1) β) {x : P}
    (hd : MDifferentiableAt 𝓘(ℝ, P) J (p ∘ ρ) x) (X Y : P) :
    β x ![X, Y] =
      w (p (ρ x)) ![mfderiv 𝓘(ℝ, P) J (p ∘ ρ) x X, mfderiv 𝓘(ℝ, P) J (p ∘ ρ) x Y] := by
  have hv : ∀ X : P, velocity I (fun t : ℝ => (ρ (x + t • X)).1) =
      holonomyVelocity I 𝓘(ℝ, P) (fun y => (ρ y).1) x X := fun X => funext fun γ => by
    have h0 : x + (0 : ℝ) • X = x := by simp
    have hl : HasDerivAt (fun t : ℝ => x + t • X) X 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add x
    have hγ : MDifferentiable 𝓘(ℝ, P) I fun y => (ρ y).1 γ :=
      (hβ.isFamily.1 γ).mdifferentiable (by simp)
    have hr : MDifferentiable I I fun k : G => k * ((ρ x).1 γ)⁻¹ :=
      (contMDiff_mul_right (I := I) (n := ∞)).mdifferentiable (by simp)
    have h1 := mfderiv_comp_apply (I' := 𝓘(ℝ, P)) (I'' := I) (0 : ℝ)
      (g := fun y => (ρ y).1 γ * ((ρ x).1 γ)⁻¹) (f := fun t : ℝ => x + t • X)
      ((hr.comp hγ) _) hl.differentiableAt.mdifferentiableAt (1 : ℝ)
    have h2 := mfderiv_comp_apply (I' := I) (I'' := I) x (g := fun k : G => k * ((ρ x).1 γ)⁻¹)
      (f := fun y => (ρ y).1 γ) (hr _) (hγ x) X
    rw [h0, mfderiv_eq_fderiv] at h1
    refine Eq.trans ?_ (h1.trans ((congrArg (fun Z : P => mfderiv 𝓘(ℝ, P) I
      (fun y => (ρ y).1 γ * ((ρ x).1 γ)⁻¹) x Z) hl.deriv).trans h2))
    exact congrArg (fun y : P => @id E (mfderiv 𝓘(ℝ, ℝ) I
      (fun t : ℝ => (ρ (x + t • X)).1 γ * ((ρ y).1 γ)⁻¹) 0 (1 : ℝ))) h0
  have hβ' := hβ.apply_eq x X Y 0 fun j => j.elim0
  rw [hβ', apply_family h hc hβ.isFamily.1 hd, hv, hv, parabolicCupPairing]
  simp

end Family

section Examples

open ConePoint (Motion model)
open FlatTorusQuotient Manifold QuarterTurn TorusQuotient
open Goldman.TorusLog (Plane rep_apply)

/-- **The flat torus.**  For its standard orientation the form on the positive representations in
the multiplicative group of the reals is `m (1, 1) dx ∧ dy` in the logarithms `x`, `y` of the values
at the first and the second coordinate loop. -/
theorem isPairingForm_torus (m : LieGroup.OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ)
    (w : (y : Plane) → TangentSpace (𝓡 2) y [⋀^Fin 2]→L[ℝ] ℝ) :
    IsPairingForm 𝓘(ℝ, ℝ) (𝓡 2) (FlatTorus.orientation 2) m.form flatLogs w ↔
      w = fun _ => m.form (1 : ℝ) (1 : ℝ) • areaForm := by
  suffices h : IsPairingForm 𝓘(ℝ, ℝ) (𝓡 2) (FlatTorus.orientation 2) m.form flatLogs
      fun _ => m.form (1 : ℝ) (1 : ℝ) • areaForm from
    ⟨fun hw => isPairingForm_unique hw h, fun hw => hw ▸ h⟩
  refine ⟨⟨1, Surface.flatTorusClosedOriented.isOfType⟩, ⟨m, rfl⟩, isSmoothQuotient_flatLogs,
    fun c hc φ a b ha hb hsa hsb => ?_⟩
  have hu := FurtherTheory.velocity_mul hsa.contMDiffAt
  have hv := FurtherTheory.velocity_mul hsb.contMDiffAt
  rw [ha] at hu
  rw [hb] at hv
  rw [cupPairing_eq_areaForm m.form φ.1 hc hu hv]
  exact congrArg₂ (fun X Y : Plane => m.form (1 : ℝ) (1 : ℝ) * areaForm ![X, Y])
    (mfderiv_flatLogs hsa) (mfderiv_flatLogs hsb)

/-- **The form varies with the point.**  In the coordinates `(x, exp x * y)` the form of the torus
is `exp (-x)` times the area form. -/
theorem isPairingForm_scaledTorus (m : LieGroup.OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ)
    (w : (y : Plane) → TangentSpace (𝓡 2) y [⋀^Fin 2]→L[ℝ] ℝ) :
    IsPairingForm 𝓘(ℝ, ℝ) (𝓡 2) (FlatTorus.orientation 2) m.form (scale ∘ flatLogs) w ↔
      w = fun y : Plane => (Real.exp (-y 0) * m.form (1 : ℝ) (1 : ℝ)) • areaForm := by
  have h := isPairingForm_comp scale ((isPairingForm_torus m _).2 rfl)
  have hw : (fun y : Plane => (m.form (1 : ℝ) (1 : ℝ) • areaForm).compContinuousLinearMap
      (mfderiv (𝓡 2) (𝓡 2) scale.symm y)) =
        fun y : Plane => (Real.exp (-y 0) * m.form (1 : ℝ) (1 : ℝ)) • areaForm := funext fun y => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv (f : Plane → Plane) : (fun i => f (v i)) = ![f (v 0), f (v 1)] :=
      funext fun i => by fin_cases i <;> rfl
    refine (congrArg (fun s : ℝ => m.form (1 : ℝ) (1 : ℝ) * s)
      ((congrArg areaForm (hv fun X => mfderiv (𝓡 2) (𝓡 2) scale.symm y X)).trans
        ((areaForm_mfderiv_scale_symm y (v 0) (v 1)).trans
          (congrArg (fun u => Real.exp (-y 0) * areaForm u) (hv id).symm)))).trans ?_
    exact (mul_left_comm (_ : ℝ) _ _).trans (mul_assoc _ _ _).symm
  exact ⟨fun h' => (isPairingForm_unique h' h).trans hw, fun h' => h' ▸ hw ▸ h⟩

/-- A single representation is not open, so it has no form. -/
theorem not_isPairingForm_singleton (m : LieGroup.OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ)
    (w : (y : EuclideanSpace ℝ (Fin 0)) → TangentSpace (𝓡 0) y [⋀^Fin 2]→L[ℝ] ℝ) :
    ¬ IsPairingForm 𝓘(ℝ, ℝ) (𝓡 0) (FlatTorus.orientation 2) m.form
      (fun _ : ({1} : Set (LoopGroup →* ℝˣ)) => 0) w := fun h => by
  let _ := homTopology LoopGroup ℝˣ
  have hc : Continuous fun x : Plane => (flatRep x).1 :=
    continuous_induced_rng.2 (continuous_pi fun γ => (contMDiff_rep (windings γ)).continuous)
  have h0 : (flatRep 0).1 = 1 := MonoidHom.ext fun γ => Units.ext (by
    simp [flatRep, rep_apply, RealLine.expUnit, Goldman.TorusLog.lin])
  refine not_isOpen_singleton (0 : Plane) ?_
  convert h.isSmoothQuotient.isOpen.preimage hc using 1
  exact Set.ext fun x => ⟨fun hx => hx ▸ h0, fun hx =>
    Function.LeftInverse.injective flatLogs_flatRep (Subtype.ext (hx.trans h0.symm))⟩

/-- A degenerate form on the Lie algebra has no form on the quotient. -/
theorem not_isPairingForm_zero : ¬ IsPairingForm 𝓘(ℝ, ℝ) (𝓡 2) (FlatTorus.orientation 2) 0 flatLogs
    fun _ => (0 : Plane [⋀^Fin 2]→L[ℝ] ℝ) := fun h => by
  obtain ⟨m, hm⟩ := h.isOrthogonalStructure
  have h1 : (1 : ℝ) = 0 := m.nondegenerate.1 (1 : ℝ) fun _ => by
    rw [hm]
    rfl
  exact one_ne_zero h1

/-- **The group acts on the coefficients.**  A point is the quotient of the representations of the
fundamental group of the flat torus by quarter turns of the plane, and its form is zero. -/
theorem isPairingForm_turns (m : LieGroup.OrthogonalStructure model Motion) :
    IsPairingForm model (𝓡 0) (FlatTorus.orientation 2) m.form
      (fun _ : turns => (0 : EuclideanSpace ℝ (Fin 0))) 0 := by
  refine ⟨⟨1, Surface.flatTorusClosedOriented.isOfType⟩, ⟨m, rfl⟩, isSmoothQuotient_turns,
    fun c hc φ a b ha hb hsa hsb => ?_⟩
  have hu := FurtherTheory.velocity_mul hsa.contMDiffAt
  have hv := FurtherTheory.velocity_mul hsb.contMDiffAt
  rw [ha] at hu
  rw [hb] at hv
  exact (cupPairing_eq_zero m φ.2 hc hu hv).symm

/-- The plane is not closed, so it has no form. -/
theorem not_isPairingForm_plane (oS : Orientation (𝓡 2) Plane)
    (m : LieGroup.OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ)
    (w : (y : EuclideanSpace ℝ (Fin 0)) → TangentSpace (𝓡 0) y [⋀^Fin 2]→L[ℝ] ℝ) :
    ¬ IsPairingForm 𝓘(ℝ, ℝ) (𝓡 0) oS m.form
      (fun _ : (Set.univ : Set ((FundamentalGroup Plane 0)ᵐᵒᵖ →* ℝˣ)) => 0) w := fun h => by
  obtain ⟨g, hS⟩ := h.isClosedSurface
  exact not_compactSpace_iff.2 inferInstance hS.compactSpace

end Examples

end StatementNotions.PairingFormSanity

end
