import Canon.Other.Proofs.Lemmas.Skein.Coefficients.Change
import Canon.Other.Proofs.Lemmas.Skein.Generation
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# Chebyshev–Frobenius homomorphisms under change of coefficients

The simple closed curves generate and Chebyshev polynomials have integral coefficients. So a
Chebyshev–Frobenius homomorphism descends along a change of coefficients that is injective on the
skein algebra, and every one extends along any change of coefficients; both keep central values.
-/

noncomputable section

open scoped Manifold ContDiff
open Module

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {R S : Type*} [CommRing R] [CommRing S]

namespace SkeinAlgebra

/-- The change of coefficients carries scalars to scalars. -/
theorem coeffMap_algebraMap (f : R →+* S) {A : Rˣ} {B : Sˣ} (h : Units.map (f : R →* S) A = B)
    (r : R) :
    coeffMap (o := o) f h (algebraMap R (SkeinAlgebra o R A) r) =
      algebraMap S (SkeinAlgebra o S B) (f r) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, coeffMap_one, Algebra.algebraMap_eq_smul_one]

/-- A ring homomorphism that is injective and keeps the basis links is injective on skein
algebras. -/
theorem coeffMap_injective_of_basis {f : R →+* S} (hf : Function.Injective f) {A : Rˣ} {B : Sˣ}
    (h : Units.map (f : R →* S) A = B) {ι : Type*}
    {L : ι → FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (b : Module.Basis ι R (SkeinAlgebra o R A)) (b' : Module.Basis ι S (SkeinAlgebra o S B))
    (hb : ∀ i, b i = mk o R A (L i)) (hb' : ∀ i, b' i = mk o S B (L i)) :
    Function.Injective (coeffMap (o := o) f h) := fun x y hxy => b.ext_elem fun i => hf <| by
  rw [← repr_coefficientHom (f := coeffRingHom f h) (coeffMap_mk f h)
      (fun r x => map_smulₛₗ (coeffMap f h) r x) b b' hb hb' x i,
    ← repr_coefficientHom (f := coeffRingHom f h) (coeffMap_mk f h)
      (fun r x => map_smulₛₗ (coeffMap f h) r x) b b' hb hb' y i]
  exact congrArg (fun z => b'.repr z i) hxy

end SkeinAlgebra

namespace IsChebyshevThreading

open SkeinAlgebra

variable {f : R →+* S} {ε ζ : Rˣ} {ε' ζ' : Sˣ} (hε : Units.map (f : R →* S) ε = ε')
  (hζ : Units.map (f : R →* S) ζ = ζ') {m : ℕ}

include hε in
/-- A Chebyshev–Frobenius homomorphism descends along a change of coefficients that is injective
on the target, with central values if it has them. -/
theorem exists_descent [T2Space F] (hE : finrank ℝ E = 2)
    (hinj : Function.Injective (coeffMap (o := o) f hζ))
    {Ch : SkeinAlgebra o S ε' →ₐ[S] SkeinAlgebra o S ζ'} (hCh : IsChebyshevThreading m Ch) :
    ∃ Ch₀ : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ, IsChebyshevThreading m Ch₀ ∧
      ((∀ x, Ch x ∈ Subalgebra.center S (SkeinAlgebra o S ζ')) →
        ∀ x, Ch₀ x ∈ Subalgebra.center R (SkeinAlgebra o R ζ)) := by
  let P := coeffRingHom (o := o) f hε
  let Q := coeffRingHom (o := o) f hζ
  let T : Subalgebra R (SkeinAlgebra o R ε) :=
    { ((Q.range.comap (Ch.toRingHom.comp P))) with
      algebraMap_mem' := fun r => ⟨algebraMap R _ r, by
        show coeffMap f hζ _ = Ch (coeffMap f hε _)
        rw [coeffMap_algebraMap, coeffMap_algebraMap, AlgHom.commutes]⟩ }
  have htop : ∀ x, ∃ y, Q y = Ch (P x) := fun x => by
    have hle : (⊤ : Subalgebra R (SkeinAlgebra o R ε)) ≤ T := by
      rw [← adjoin_simpleClosedCurve_eq_top o R ε hE]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨γ, rfl⟩
      refine ⟨Polynomial.aeval (γ.skein o R ζ) (Polynomial.Chebyshev.C R (m : ℤ)), ?_⟩
      show coeffMap f hζ _ = Ch (coeffMap f hε (mk o R ε γ.flatLift))
      rw [coeffMap_aeval, Polynomial.Chebyshev.map_C, coeffMap_mk]
      exact (congrArg (fun z => Polynomial.aeval z _) (coeffMap_mk f hζ γ.flatLift)).trans
        (hCh γ).symm
    exact hle Algebra.mem_top
  choose g hg using htop
  have hQ : Function.Injective Q := hinj
  let Ch₀ : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ :=
    { toFun := g
      map_one' := hQ (by rw [hg, map_one, map_one, map_one])
      map_mul' := fun x y => hQ (by rw [hg, map_mul, map_mul, map_mul, hg, hg])
      map_zero' := hQ (by rw [hg, map_zero, map_zero, map_zero])
      map_add' := fun x y => hQ (by rw [hg, map_add, map_add, map_add, hg, hg])
      commutes' := fun r => hQ (by
        rw [hg]
        show Ch (coeffMap f hε _) = coeffMap f hζ _
        rw [coeffMap_algebraMap, coeffMap_algebraMap, AlgHom.commutes]) }
  refine ⟨Ch₀, fun γ => hQ ((hg _).trans ?_),
    fun hc x => Subalgebra.mem_center_iff.2 fun y => hQ ?_⟩
  · show Ch (coeffMap f hε (mk o R ε γ.flatLift)) = coeffMap f hζ _
    rw [coeffMap_aeval, Polynomial.Chebyshev.map_C, coeffMap_mk]
    exact (hCh γ).trans
      (congrArg (fun z => Polynomial.aeval z _) (coeffMap_mk f hζ γ.flatLift).symm)
  · rw [map_mul, map_mul]
    show Q y * Q (g x) = Q (g x) * Q y
    rw [hg]
    exact Subalgebra.mem_center_iff.1 (hc _) _

include hε hζ in
/-- A Chebyshev–Frobenius homomorphism extends along every change of coefficients, with central
values if it has them. -/
theorem exists_extension {Ch₀ : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ}
    (hCh : IsChebyshevThreading m Ch₀) :
    ∃ Ch : SkeinAlgebra o S ε' →ₐ[S] SkeinAlgebra o S ζ', IsChebyshevThreading m Ch ∧
      ((∀ x, Ch₀ x ∈ Subalgebra.center R (SkeinAlgebra o R ζ)) →
        ∀ x, Ch x ∈ Subalgebra.center S (SkeinAlgebra o S ζ')) := by
  have hεS : ((ε' : Sˣ) : S) = f ε := (congrArg Units.val hε.symm : _)
  have hεS' : ((ε'⁻¹ : Sˣ) : S) = f (ε⁻¹ : Rˣ) := by
    rw [← hε, ← map_inv]; rfl
  let q : SkeinAlgebra o R ε →ₛₗ[f] SkeinAlgebra o S ζ' :=
    (coeffMap (o := o) f hζ).comp Ch₀.toLinearMap
  let l : SkeinAlgebra o S ε' →ₗ[S] SkeinAlgebra o S ζ' :=
    SkeinModule.lift (fun L => q (mk o R ε L))
      (fun L L' h => congrArg q (mk_eq_of_isIsotopic o R ε (.rel _ _ h)))
      (fun L LA LB h => by
        rw [show mk o R ε L = (ε : R) • mk o R ε LA + (↑ε⁻¹ : R) • mk o R ε LB from
          SkeinModule.mk_kauffmanTriple h, map_add, map_smulₛₗ, map_smulₛₗ, hεS, hεS'])
      (fun L L' h => by
        rw [show mk o R ε L' = -((ε : R) ^ 2 + (↑ε⁻¹ : R) ^ 2) • mk o R ε L from
          SkeinModule.mk_trivialCircleExtension h, map_smulₛₗ, hεS, hεS', map_neg, map_add,
          map_pow, map_pow])
  have hl : ∀ L, l (mk o S ε' L) = coeffMap f hζ (Ch₀ (mk o R ε L)) :=
    SkeinModule.lift_mk _ _ _ _
  have hone : l 1 = 1 := (hl (FramedLink.emptyLink _ _)).trans
    (((congrArg (coeffMap f hζ) (map_one Ch₀)).trans (coeffMap_one f hζ)))
  have hmul : ∀ x y, l (x * y) = l x * l y := fun x y => by
    induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [add_mul, ha, hb]
    | hmk r L =>
    induction y using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hmk s K =>
      rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, mk_mul_mk, hl, hl, hl,
        smul_mul_smul_comm, ← coeffMap_mul, ← map_mul, mk_mul_mk]
  refine ⟨AlgHom.ofLinearMap l hone hmul, fun γ => (hl γ.flatLift).trans ?_, fun hc x => ?_⟩
  · rw [show Ch₀ (mk o R ε γ.flatLift) = _ from hCh γ, coeffMap_aeval,
      Polynomial.Chebyshev.map_C]
    exact congrArg (fun z => Polynomial.aeval z _) (coeffMap_mk f hζ γ.flatLift)
  · show l x ∈ _
    induction x using SkeinAlgebra.induction_on with
    | h0 => rw [map_zero]; exact zero_mem _
    | hadd a b ha hb => rw [map_add]; exact add_mem ha hb
    | hmk r L =>
      rw [map_smul]
      refine Subalgebra.smul_mem _ (Subalgebra.mem_center_iff.2 fun y => ?_) r
      induction y using SkeinAlgebra.induction_on with
      | h0 => simp
      | hadd a b ha hb => simp only [add_mul, mul_add, ha, hb]
      | hmk s K =>
        rw [smul_mul_assoc, mul_smul_comm, hl, ← coeffMap_mk f hζ, ← coeffMap_mul, ← coeffMap_mul,
          Subalgebra.mem_center_iff.1 (hc (mk o R ε L)) (mk o R ζ K)]

end IsChebyshevThreading

end Canon

end
