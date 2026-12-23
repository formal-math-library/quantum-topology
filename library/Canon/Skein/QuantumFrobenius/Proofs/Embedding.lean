/-
Chebyshev–Frobenius homomorphisms of surfaces of finite type: existence, injectivity, centrality.
-/
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Lemmas.Links2.Proofs.Skein.CurveClass
import Canon.Lemmas.Skein.FrobeniusEmbedding.Multicurve
import Canon.Lemmas.Skein.OrderlyGeneration.ChebyshevNatural
import Canon.Skein.AzumayaLocus.Proofs.Threading

/-!
# Chebyshev–Frobenius homomorphisms of surfaces of finite type

Chebyshev–Frobenius homomorphisms from the skein algebra at `1` exist at roots of unity of odd
order and are determined by their values on multicurves, so they commute with the maps induced by
embeddings of surfaces.  On a connected surface of finite type they are injective with central
image.

## Main results

* `Skein.SkeinAlgebra.algHom_ext_of_curveClass`: the classes of simple closed curves generate.
* `Skein.SkeinAlgebra.exists_isChebyshevFrobenius`
* `Skein.SkeinAlgebra.exists_injective_central_chebyshevFrobenius`
* `Skein.SkeinAlgebra.map_prodMap_id_of_multicurve`
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] [BoundarylessManifold I F] {o : Manifold.Orientation I F}

open Published2.Links.SkeinBoundary in
/-- Homomorphisms from a skein algebra that agree on the classes of simple closed curves are
equal. -/
theorem algHom_ext_of_curveClass (hE : Module.finrank ℝ E = 2) {R : Type*} [CommRing R] {A : Rˣ}
    {B : Type*} [Semiring B] [Algebra R B] {f g : SkeinModule (thickenedOrientation o) R A →ₐ[R] B}
    (h : ∀ K : Knot.Link I F 1, f (curveClass o R A K.carrier) = g (curveClass o R A K.carrier)) :
    f = g := by
  let e := OtherBridge.skeinAlgebraEquiv R A o hE
  have key : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top
      (Canon.SkeinAlgebra.adjoin_simpleClosedCurve_eq_top o.toOther R A hE) ?_
    rintro _ ⟨γ, rfl⟩
    let K : Knot.Link I F 1 := curvesLink (fun _ => γ) Subsingleton.pairwise
    have hK : K.carrier = γ.range := (carrier_curvesLink _ _).trans (Set.iUnion_const _)
    have hγ : e (Canon.SkeinAlgebra.mk o.toOther R A γ.flatLift) = curveClass o R A K.carrier :=
      (OtherBridge.algEquivOfThickens_skein o _ _ γ).trans (congrArg _ hK.symm)
    exact (congrArg f hγ).trans ((h K).trans (congrArg g hγ).symm)
  exact AlgHom.ext fun x => by simpa using DFunLike.congr_fun key (e.symm x)

variable [I.Boundaryless]

/-- At a root of unity of odd order `ℓ` there is a Chebyshev–Frobenius homomorphism from the skein
algebra at `1`.  It comes from one that threads curves with vector fields. -/
theorem exists_isChebyshevFrobenius (o : Manifold.Orientation I F) (hE : Module.finrank ℝ E = 2)
    {ℓ : ℕ} (hℓ : Odd ℓ) {ζ : ℂˣ} (hζ : orderOf ζ = ℓ) :
    ∃ Ch : Canon.SkeinAlgebra o.toOther ℂ 1 →ₐ[ℂ] Canon.SkeinAlgebra o.toOther ℂ ζ,
      Canon.IsChebyshevThreading ℓ Ch ∧
        IsChebyshevFrobenius ℓ ((OtherBridge.skeinAlgebraEquiv ℂ 1 o hE).arrowCongr
          (OtherBridge.skeinAlgebraEquiv ℂ ζ o hE) Ch).toLinearMap := by
  obtain ⟨hN, hε⟩ := Canon.orderOf_pow_four_eq_and_pow_sq hℓ hζ
  have hprim : IsPrimitiveRoot ((ζ : ℂ) ^ 4) ℓ := hN ▸ Canon.isPrimitiveRoot_pow_four_orderOf
  have h := Canon.SkeinAlgebra.exists_chebyshevFrobenius_isThreading (o := o.toOther) hℓ.pos hprim
    (Canon.SkeinModule.threaded_kauffmanTriple hℓ.pos hprim)
  rw [hε] at h
  obtain ⟨Ch, hCh, hL⟩ := h
  exact ⟨Ch, hCh, OtherBridge.isChebyshevFrobenius_of_isThreading o hE hL⟩

/-- On a connected surface of finite type, a Chebyshev–Frobenius homomorphism from the skein algebra
at `1` to that at a root of unity of odd order exists, is injective and has central image. -/
theorem exists_injective_central_chebyshevFrobenius [ConnectedSpace F]
    (hF : Canon.IsFiniteTypeSurface I F) (o : Manifold.Orientation I F) {ℓ : ℕ} (hℓ : Odd ℓ)
    {ζ : ℂˣ} (hζ : orderOf ζ = ℓ) :
    ∃ Fr : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ,
      IsChebyshevFrobenius ℓ Fr.toLinearMap ∧ Function.Injective Fr ∧
        Fr.range ≤ Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) := by
  have : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  have h4 : ¬4 ∣ orderOf ζ := fun ⟨c, hc⟩ => by obtain ⟨k, hk⟩ := hℓ; omega
  obtain ⟨Ch, hCh, hFr⟩ := exists_isChebyshevFrobenius o hF.1 hℓ hζ
  have hinj : Function.Injective Ch := hF.injective_of_isChebyshevThreading two_ne_zero
    (fun A G hG => hG.exists_rules ℂ A hF.1) hCh
  have hcen := Canon.IsChebyshevThreading.adjoin_range_union_le_center hF.1
    (orderOf_pos_iff.1 (hζ ▸ hℓ.pos)) h4
    ((Canon.orderOf_pow_four_eq_and_pow_sq hℓ hζ).1.symm ▸ hCh)
  refine ⟨_, hFr, (OtherBridge.skeinAlgebraEquiv ℂ ζ o hF.1).injective.comp
    (hinj.comp (OtherBridge.skeinAlgebraEquiv ℂ 1 o hF.1).symm.injective), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact MulEquivClass.apply_mem_center (OtherBridge.skeinAlgebraEquiv ℂ ζ o hF.1)
    (hcen (Algebra.subset_adjoin (.inl ⟨_, rfl⟩)))

/-- **Naturality.**  A Chebyshev–Frobenius homomorphism of degree `ℓ` commutes with the maps induced
by an orientation-preserving embedding `j` of surfaces, the map on the target surface being any
homomorphism of algebras with the values `T_ℓ(γ_1) ⋯ T_ℓ(γ_k)` on multicurves. -/
theorem map_prodMap_id_of_multicurve {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
    {o' : Manifold.Orientation I' F'} (hE : Module.finrank ℝ E = 2) {j : F' → F}
    (hj : ContMDiff I' I ∞ j) (hinj : Function.Injective j) (ho : o'.Preserves o j)
    {ℓ : ℕ} (hℓ : Odd ℓ) {ζ : ℂˣ} (hζ : orderOf ζ = ℓ)
    {Ch : SkeinModule (thickenedOrientation o') ℂ 1 →ₐ[ℂ]
      SkeinModule (thickenedOrientation o') ℂ ζ}
    (hCh : IsChebyshevFrobenius ℓ Ch.toLinearMap)
    {g : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] SkeinModule (thickenedOrientation o) ℂ ζ}
    (hg : ∀ (k : ℕ) (K : Knot.Link I F k), g (curveClass o ℂ 1 K.carrier) =
      (List.ofFn fun i : Fin k =>
        aeval (curveClass o ℂ ζ (Set.range (K i))) (Chebyshev.C ℂ ℓ)).prod)
    (x : SkeinModule (thickenedOrientation o') ℂ 1) :
    SkeinModule.map (thickenedOrientation o') (thickenedOrientation o) ℂ ζ (Prod.map j id) (Ch x) =
      g (SkeinModule.map (thickenedOrientation o') (thickenedOrientation o) ℂ 1 (Prod.map j id)
        x) := by
  obtain ⟨_, -, hCh'⟩ := exists_isChebyshevFrobenius o hE hℓ hζ
  rw [algHom_ext_of_curveClass hE fun K =>
    (hg 1 K).trans (hCh'.map_curveClass_multicurve K).symm]
  exact mapAlgHom_chebyshevFrobenius hj hinj ho hCh hCh' x

end Skein.SkeinAlgebra
