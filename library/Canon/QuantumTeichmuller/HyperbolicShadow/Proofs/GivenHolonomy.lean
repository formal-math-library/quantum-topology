/-
The clauses of the intertwiner invariant for a given holonomy of the fibre.
-/
import Canon.Lemmas.FareySet.LiftEquivariance
import Canon.Lemmas.FareySet.SymmetryIsotopy
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.Hyperbolic.DeckHolonomyFibre
import Canon.Lemmas.FurtherNotions.FuchsianComponent.PeripheralDeck
import Canon.Lemmas.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.CoreRepresentation
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.FibreCore
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.FuchsianComponent
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.TypeCompact
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.Representation
import Canon.Surface.Punctured
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The clauses for a given holonomy

Let `r` be the holonomy of the fibre on the deck group.  It is injective, lies in the Fuchsian
component, sends the peripheral elements to parabolics, is conjugate to its composition with
every lift, has one tuple of parameters along each triangulation, and is the shadow of one cusped
irreducible representation, on which every lift has an intertwiner, unique up to conjugation and
a scalar.

## Main results

* `FareySet.IdealTriangulation.exists_cuspData_of_deckHolonomy`: the equivariant cusp map.
* `QuantumTeichmuller.deckHolonomy_clauses`: the properties of the holonomy.
* `QuantumTeichmuller.cusped_representation_clauses`: existence and uniqueness of the
  representation, and the intertwiner.
* `QuantumTeichmuller.intertwiner_unique`: the invariance of the intertwiner.
-/

open scoped Manifold ContDiff MatrixGroups
open MulOpposite Hyperbolic CentralFractionEval Skein Skein.QuantumTorus
open FareySet FareySet.IdealTriangulation

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {π : E → S} {cusp : C → Filter E} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {g k : ℕ}

omit [DecidableEq ι] in
/-- **The cusp map of a holonomy on the deck group**: the parabolics, the parameters and, for
each lift of the monodromy, the Möbius transformation that moves the cusp map. -/
theorem exists_cuspData_of_deckHolonomy (T₀ : IdealTriangulation G π cusp ι)
    (hS : Surface.IsOfType S g 0 k) {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {f : S ≃ₜ S}
    (ho : InducesOrientation o π cusp) (hf : o.Preserves o f)
    {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hr : IsDeckHolonomy o f T₀.isQuotientCoveringMap r) :
    Function.Injective r ∧
    (∀ (c : C) (a : G), a • c = c → ∀ A : SL(2, ℂ),
      QuotientGroup.mk A = r a → (A 0 0 + A 1 1) ^ 2 = 4) ∧
    ∃ (z : C → OnePoint ℂ) (X : IdealTriangulation G π cusp ι → ι → ℂ),
      (∀ a c, z (a • c) = pslBoundary (r a) (z c)) ∧ Function.Injective z ∧
      (∀ z' : C → OnePoint ℂ, (∀ a c, z' (a • c) = pslBoundary (r a) (z' c)) → z' = z) ∧
      (∀ (T : IdealTriangulation G π cusp ι) (h : ι) (v₁ v₂ v₃ v₄ : C),
        T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
          X T h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) ∧
      (∀ T : IdealTriangulation G π cusp ι, ∏ h, X T h = 1) ∧
      ∀ Φ : orderNormalizer G C, IsSymmetryOver π cusp f Φ →
        ∃ A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
          (∀ c, z ((Φ : Equiv.Perm C) c) = pslBoundary A (z c)) ∧
          ∀ a a' : G, (∀ c : C, (Φ : Equiv.Perm C) (a • c) = a' • (Φ : Equiv.Perm C) c) →
            r a' = A * r a * A⁻¹ := by
  obtain ⟨x₀, e, r₀, hr₀, he⟩ := isDeckHolonomy_iff_isFibreHolonomy.1 hr
  obtain ⟨Φ₀, ψ₀, hψ₀, hψ₀c⟩ := T₀.exists_isSymmetryOver ho hf
  obtain ⟨hinj, hpar, z, X, hz, hzi, huniq, -, hX, -, hprod⟩ :=
    exists_parameters_of_fibreHolonomy (φ := (Φ₀ : Equiv.Perm C)) T₀ hS hr₀ e he hψ₀ hψ₀c
  refine ⟨hinj, hpar, z, X, hz, hzi, huniq, hX, hprod, ?_⟩
  rintro Φ ⟨ψ, hψ, hψc⟩
  obtain ⟨-, -, z₁, -, hz₁, -, -, ⟨α, A, hα, hconj, hA⟩, -⟩ :=
    exists_parameters_of_fibreHolonomy (φ := (Φ : Equiv.Perm C)) T₀ hS hr₀ e he hψ hψc
  obtain rfl := huniq z₁ hz₁
  refine ⟨A, hA, fun a a' h => ?_⟩
  obtain ⟨c₁, c₂, c₃, h12, -, -⟩ := T₀.exists_three
  have hfix : ∀ c, (a'⁻¹ * α a) • (Φ : Equiv.Perm C) c = (Φ : Equiv.Perm C) c := fun c => by
    rw [mul_smul, inv_smul_eq_iff, ← h, hα]
  have h1 := T₀.eq_one_of_smul_eq _ _ _ ((Φ : Equiv.Perm C).injective.ne h12) (hfix c₁) (hfix c₂)
  rw [← hconj, ← inv_mul_eq_one.1 h1]

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] [Fintype ι] [DecidableEq ι] in
/-- Two symmetries over one homeomorphism move every triangulation alike. -/
theorem map_eq_map_of_isSymmetryOver [T2Space S] [LocallyCompactSpace S] [LocallyConnectedSpace S]
    (T : IdealTriangulation G π cusp ι) {f : S ≃ₜ S} {Φ Φ' : orderNormalizer G C}
    (h : IsSymmetryOver π cusp f Φ) (h' : IsSymmetryOver π cusp f Φ') :
    T.map Φ' = T.map Φ := by
  have := T.isFareyAction
  obtain ⟨a, ha⟩ := T.exists_smul_of_isotopy ⟨Prod.snd, continuous_snd⟩
    (fun t => (Homeomorph.refl S).isHomeomorph) (fun _ => rfl) (fun _ => rfl) h h'
  have hmul : Φ' = smulPerm a * Φ := Subtype.ext (Equiv.ext ha)
  show Φ' • T = Φ • T
  rw [hmul, mul_smul, smulPerm_smul]

end IdealTriangulation

namespace CoreRepresentation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An intertwiner matches the values at the generators. -/
theorem IsIntertwiner.hom_gen {ρ : CoreRepresentation G p cusp ι q V} {Φ : orderNormalizer G C}
    {L : V ≃ₗ[ℂ] V} (h : ρ.IsIntertwiner Φ L) (T : IdealTriangulation G p cusp ι)
    {T' : IdealTriangulation G p cusp ι} (hT' : T' = T.map Φ) (i : ι) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i) :
    ρ.hom T' (InnerChekhovFock.gen q T' i hi') =
      L.conjAlgEquiv ℂ (ρ.hom T (InnerChekhovFock.gen q T i hi)) := by
  subst hT'
  obtain ⟨A, hA, hL⟩ := h T
  rw [← hA i hi hi']
  exact hL _

end CoreRepresentation

end FareySet

namespace QuantumTeichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {G C E : Type} [Group G] [CircularOrder C] [MulAction G C]
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {π : E → S} {cusp : C → Filter E}
  {ι₀ : S → Sbar} {g k n : ℕ}

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The deck group of a punctured surface is free of finite rank. -/
theorem exists_freeGroup_mulEquiv (hS : Surface.IsPuncturedSurface ι₀ g k) (hk : 1 ≤ k)
    (hπ : IsQuotientCoveringMap π G) :
    ∃ X : Type, Finite X ∧ Nonempty (FreeGroup X ≃* G) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨D, hD, hdisj, hrange⟩ := hS.exists_centred_discs
  obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  let e : π ⁻¹' {π e₀} := ⟨e₀, rfl⟩
  obtain ⟨ψ, -⟩ := Surface.exists_mulEquiv_freeGroup_punctured hS.1 hS.2.1.isEmbedding hD
    (fun i j hij => (hdisj hij).mono (Set.image_subset_range _ _) (Set.image_subset_range _ _))
    hrange (π e₀)
  let f := MulEquiv.ofBijective (hπ.fundamentalGroupToMulOpposite e)
    ⟨hπ.fundamentalGroupToMulOpposite_injective e, hπ.fundamentalGroupToMulOpposite_surjective e⟩
  exact ⟨_, inferInstance, ⟨ψ.symm.trans (f.trans (MulEquiv.inv' G).symm)⟩⟩

/-- **The properties of the holonomy of the fibre**, its uniqueness aside. -/
theorem deckHolonomy_clauses (hS : Surface.IsPuncturedSurface ι₀ g k) (hk : 1 ≤ k)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S)
    (T₀ : FareySet.IdealTriangulation G π cusp (Fin n)) (ho : InducesOrientation o π cusp)
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hφ : o.Preserves o φ)
    (r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hr : Hyperbolic.IsDeckHolonomy o φ.toHomeomorph T₀.isQuotientCoveringMap r) :
    Function.Injective r ∧ Hyperbolic.IsInFuchsianComponent T₀.isQuotientCoveringMap r ∧
      (∀ (c : C) (a : G), a • c = c → a ≠ 1 → ∀ M : SL(2, ℂ),
        (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r a →
          (Matrix.SpecialLinearGroup.toGL M).IsParabolic) ∧
      (∀ Φ : orderNormalizer G C, IsSymmetryOver π cusp φ.toHomeomorph Φ → ∃ A, ∀ a a' : G,
        (∀ c : C, (Φ : Equiv.Perm C) (a • c) = a' • (Φ : Equiv.Perm C) c) →
          r a' = A * r a * A⁻¹) ∧
      ∀ T : FareySet.IdealTriangulation G π cusp (Fin n),
        ∃! x, ∃ z, T.IsShearBendCoordinates r z x := by
  obtain ⟨hinj, hpar, z, X, hz, hzi, huniq, hX, hprod, hsym⟩ :=
    T₀.exists_cuspData_of_deckHolonomy hS.isOfType ho hφ hr
  obtain ⟨Y, _, ⟨e⟩⟩ := exists_freeGroup_mulEquiv hS hk T₀.isQuotientCoveringMap
  have : Countable (FreeGroup Y) :=
    Function.Surjective.countable (f := FreeGroup.mk) Quot.mk_surjective
  have : Countable G := e.symm.injective.countable
  obtain ⟨r₁, hr₁, -, hd, hreal, hmem⟩ :=
    T₀.exists_typePreserving_fuchsian hS.isOfType hinj hpar hz hzi (hX T₀) (hprod T₀)
  refine ⟨hinj, ⟨r₁, hr₁, hd, hreal, connectedComponentIn_mono _ ?_ hmem⟩, fun c a hca ha M hM =>
    isParabolic_of_trace_sq hinj ha hM (by rw [Matrix.trace_fin_two, hpar c a hca M hM]),
    fun Φ hΦ => (hsym Φ hΦ).imp fun A hA => hA.2, fun T => ?_⟩
  · rintro _ ⟨s, hs, hC, rfl⟩
    exact ⟨s, hs, fun a ha ha1 => (ha.exists_smul_eq T₀).elim fun c hc => hC c a hc ha1, rfl⟩
  have := T.isFareyAction
  refine ⟨fun i => X T i.1, ⟨z, hz, fun a b hab => ?_, fun i v₁ v₂ v₃ v₄ hq hl =>
    hX T i.1 v₁ v₂ v₃ v₄ hq hl⟩, ?_⟩
  · intro he
    obtain rfl := hzi he
    have h0 := T.label_eq_none_of_isDiag s(a, a) (by simp)
    unfold IdealTriangulation.IsEdge at hab
    rw [h0] at hab
    cases hab
  · rintro x ⟨z', hz', -, hx⟩
    funext i
    obtain rfl := huniq z' hz'
    obtain ⟨s, hs⟩ := T.exists_label_eq i.1
    induction s using Sym2.ind with
    | _ v₂ v₄ =>
      obtain ⟨v₁, v₃, hq⟩ := i.2.exists_isLiftedSquare hs
      rw [hx i v₁ v₂ v₃ v₄ hq hs, hX T i.1 v₁ v₂ v₃ v₄ hq hs]

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A representation with shadow a conjugate of `r` has the parameters of the cusp map of `r` as
`N`-th powers. -/
theorem pow_eq_of_isHyperbolicShadow {q : ℂˣ} {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : CoreRepresentation G π cusp (Fin n) q V}
    {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {z : C → OnePoint ℂ}
    {X : FareySet.IdealTriangulation G π cusp (Fin n) → Fin n → ℂ}
    (huniq : ∀ z' : C → OnePoint ℂ, (∀ a c, z' (a • c) = pslBoundary (r a) (z' c)) → z' = z)
    (hX : ∀ (T : FareySet.IdealTriangulation G π cusp (Fin n)) (h : Fin n) (v₁ v₂ v₃ v₄ : C),
      T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
        X T h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃))
    (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) {z' : C → OnePoint ℂ}
    (h : ρ.IsHyperbolicShadow N ((MulAut.conj A).toMonoidHom.comp r) z')
    (T : FareySet.IdealTriangulation G π cusp (Fin n)) (i : Fin n) (hi : T.IsInnerEdge i) :
    ρ.hom T (InnerChekhovFock.gen q T i hi) ^ N = X T i • 1 := by
  obtain ⟨hz', hT⟩ := h
  obtain ⟨x, ⟨-, -, hx⟩, hpow⟩ := hT T
  have hz'' : ∀ c, z' c = pslBoundary A (z c) := fun c => by
    rw [← huniq (fun c => pslBoundary A⁻¹ (z' c)) fun a c => ?_, ← Equiv.Perm.mul_apply,
      ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    rw [hz', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_assoc A,
      inv_mul_cancel_left]
  rw [hpow ⟨i, hi⟩]
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ v₂ v₄ =>
    obtain ⟨v₁, v₃, hq⟩ := hi.exists_isLiftedSquare hs
    rw [hx ⟨i, hi⟩ v₁ v₂ v₃ v₄ hq hs, hz'', hz'', hz'', hz'', shearBendRatio_pslBoundary,
      hX T i v₁ v₂ v₃ v₄ hq hs]

/-- **The cusped representation with shadow `r` and its intertwiners.** -/
theorem cusped_representation_clauses (hS : Surface.IsPuncturedSurface ι₀ g k)
    (hgk : 2 < 2 * g + k) (o : Manifold.Orientation 𝓘(ℝ, ℂ) S)
    (T₀ : FareySet.IdealTriangulation G π cusp (Fin n)) (ho : InducesOrientation o π cusp)
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hφ : o.Preserves o φ)
    (q : ℂˣ) {N : ℕ} (hN : Odd N) (hq : IsPrimitiveRoot (q : ℂ) N)
    (r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hr : Hyperbolic.IsDeckHolonomy o φ.toHomeomorph T₀.isQuotientCoveringMap r) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : CoreRepresentation G π cusp (Fin n) q V),
      (FiniteDimensional ℂ V ∧ ρ.IsIrreducible ∧ (∃ z, ρ.IsHyperbolicShadow N r z) ∧
        ρ.IsCusped) ∧ Module.finrank ℂ V = N ^ (3 * g + k - 3) ∧
      (∀ (W : Type) [AddCommGroup W] [Module ℂ W]
        (τ : CoreRepresentation G π cusp (Fin n) q W), FiniteDimensional ℂ W →
          τ.IsIrreducible → (∃ z, τ.IsHyperbolicShadow N r z) → τ.IsCusped →
            ρ.IsIsomorphic τ) ∧
      ∀ Φ : orderNormalizer G C, IsSymmetryOver π cusp φ.toHomeomorph Φ →
        ∃ L : V ≃ₗ[ℂ] V, ρ.IsIntertwiner Φ L := by
  classical
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G π cusp (Fin n) ℂ q
  have hq2 : IsPrimitiveRoot ((q : ℂ) ^ 2) N :=
    hq.pow_of_coprime 2 ((Nat.prime_two.coprime_iff_not_dvd).2 hN.not_two_dvd_nat)
  have hS' := hS.isOfType
  obtain ⟨-, hpar, z, X, hz, hzi, huniq, hX, hprod, hsym⟩ :=
    T₀.exists_cuspData_of_deckHolonomy hS' ho hφ hr
  obtain ⟨d, hom, hnt, hd, hhom, hcomp⟩ :=
    exists_core_of_cuspMap hΘ hS' hgk hq2 hq.pow_eq_one hN hz hzi hpar hX T₀ (hprod T₀)
  obtain ⟨ρ, rfl, hirr⟩ := CoreRepresentation.exists_of_takesValue hΘ T₀ hom (hhom T₀).1 hcomp
  have hcusp : ρ.IsCusped := (CoreRepresentation.isCusped_iff ρ).2 fun T => (hhom T).2.2
  refine ⟨Fin d → ℂ, inferInstance, inferInstance, ρ,
    ⟨inferInstance, hirr, ⟨z, hz, fun T => ⟨fun i => X T i.1, ⟨hz, fun a b hab he => ?_,
      fun i v₁ v₂ v₃ v₄ hl₁ hl => hX T i.1 v₁ v₂ v₃ v₄ hl₁ hl⟩,
      fun i => (hhom T).2.1 i.1 i.2⟩⟩, hcusp⟩, by rw [Module.finrank_fin_fun, hd], ?_, ?_⟩
  · obtain rfl := hzi he
    have h0 := T.label_eq_none_of_isDiag s(a, a) (by simp)
    unfold IdealTriangulation.IsEdge at hab
    rw [h0] at hab
    cases hab
  · intro W _ _ τ _ hτ ⟨z', hz'⟩ hτc
    have : Nontrivial W := hτ.1
    have hx' : ∀ (h : Fin n) (hh : T₀.IsInnerEdge h),
        τ.hom T₀ (InnerChekhovFock.gen q T₀ h hh) ^ N = X T₀ h • 1 :=
      pow_eq_of_isHyperbolicShadow huniq hX 1 (by convert hz' using 2; ext; simp) T₀
    have hc := (CoreRepresentation.isCusped_iff τ).1 hτc T₀
    obtain ⟨L, hL⟩ := exists_core_linearEquiv hS' hq2 hq.pow_eq_one hN hcomp
      (fun T T' a => CoreRepresentation.takesValue_member hq.pow_eq_one hN hτ hΘ T T' a)
      (X T₀) T₀ (hhom T₀).1 (CoreRepresentation.isIrreducible_member hτ T₀) (hhom T₀).2.1 hx'
      (hhom T₀).2.2.1 hc.1 (hhom T₀).2.2.2 hc.2
    exact ⟨L, fun T a => hL T a⟩
  · intro Φ hΦ
    obtain ⟨A, hA, -⟩ := hsym Φ hΦ
    obtain ⟨L, hL⟩ := exists_symm_intertwiner hΘ hS' hq2 hq.pow_eq_one hN hX Φ hA hcomp
      (fun T => (hhom T).1) (fun T => (hhom T).2.1) (fun T => (hhom T).2.2.1)
      (fun T => (hhom T).2.2.2) T₀
    exact ⟨L, fun T => ⟨(symmAlgEquiv q Φ T).toAlgHom,
      fun i hi hi' => symmAlgEquiv_gen Φ T i hi hi', fun a => hL T a⟩⟩

/-- **The intertwiner depends only on the monodromy and `q`.** -/
theorem intertwiner_unique (hS : Surface.IsPuncturedSurface ι₀ g k)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S)
    (T₀ : FareySet.IdealTriangulation G π cusp (Fin n)) (ho : InducesOrientation o π cusp)
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hφ : o.Preserves o φ)
    (q : ℂˣ) {N : ℕ} (hN : Odd N) (hq : IsPrimitiveRoot (q : ℂ) N)
    (r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hr : Hyperbolic.IsDeckHolonomy o φ.toHomeomorph T₀.isQuotientCoveringMap r)
    (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (ρ : CoreRepresentation G π cusp (Fin n) q V)
    (ρ' : CoreRepresentation G π cusp (Fin n) q V') (_ : FiniteDimensional ℂ V)
    (hρ : ρ.IsIrreducible) (hsh : ∃ z, ρ.IsHyperbolicShadow N r z) (hc : ρ.IsCusped)
    (_ : FiniteDimensional ℂ V') (hρ' : ρ'.IsIrreducible)
    (hsh' : ∃ z, ρ'.IsHyperbolicShadow N ((MulAut.conj A).toMonoidHom.comp r) z)
    (hc' : ρ'.IsCusped) (Φ Φ' : orderNormalizer G C)
    (hΦ : IsSymmetryOver π cusp φ.toHomeomorph Φ)
    (hΦ' : IsSymmetryOver π cusp φ.toHomeomorph Φ') (L : V ≃ₗ[ℂ] V) (L' : V' ≃ₗ[ℂ] V')
    (hL : ρ.IsIntertwiner Φ L) (hL' : ρ'.IsIntertwiner Φ' L') :
    ∃ (B : V ≃ₗ[ℂ] V') (c : ℂ), c ≠ 0 ∧
      (L' : V' →ₗ[ℂ] V') = c • B.conj (L : V →ₗ[ℂ] V) := by
  classical
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G π cusp (Fin n) ℂ q
  have hq2 : IsPrimitiveRoot ((q : ℂ) ^ 2) N :=
    hq.pow_of_coprime 2 ((Nat.prime_two.coprime_iff_not_dvd).2 hN.not_two_dvd_nat)
  have hS' := hS.isOfType
  have := hS'.t2Space
  have := ChartedSpace.locallyCompactSpace ℂ S
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have : Nontrivial V := hρ.1
  have : Nontrivial V' := hρ'.1
  obtain ⟨-, -, z, X, -, -, huniq, hX, -, -⟩ := T₀.exists_cuspData_of_deckHolonomy hS' ho hφ hr
  obtain ⟨z₁, hz₁⟩ := hsh
  obtain ⟨z₂, hz₂⟩ := hsh'
  have hc₁ := (CoreRepresentation.isCusped_iff ρ).1 hc T₀
  have hc₂ := (CoreRepresentation.isCusped_iff ρ').1 hc' T₀
  obtain ⟨B, hB⟩ := exists_core_linearEquiv hS' hq2 hq.pow_eq_one hN
    (fun T T' a => CoreRepresentation.takesValue_member hq.pow_eq_one hN hρ hΘ T T' a)
    (fun T T' a => CoreRepresentation.takesValue_member hq.pow_eq_one hN hρ' hΘ T T' a)
    (X T₀) T₀ (CoreRepresentation.isIrreducible_member hρ T₀)
    (CoreRepresentation.isIrreducible_member hρ' T₀)
    (pow_eq_of_isHyperbolicShadow huniq hX 1 (by convert hz₁ using 2; ext; simp) T₀)
    (pow_eq_of_isHyperbolicShadow huniq hX A hz₂ T₀) hc₁.1 hc₂.1 hc₁.2 hc₂.2
  obtain ⟨c, hc0, hcv⟩ := exists_conj_of_intertwiners (ρ := ρ.hom) (ρ' := ρ'.hom) Φ T₀
    (CoreRepresentation.isIrreducible_member hρ T₀) B hB L L'
    (fun i hi hi' => hL.hom_gen T₀ rfl i hi hi')
    (fun i hi hi' => hL'.hom_gen T₀ (map_eq_map_of_isSymmetryOver T₀ hΦ hΦ').symm i hi hi')
  exact ⟨B, c, hc0, LinearMap.ext fun v => by simpa [LinearEquiv.conj_apply] using hcv v⟩

end QuantumTeichmuller
