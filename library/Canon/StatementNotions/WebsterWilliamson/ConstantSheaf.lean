import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafOfModules
import Canon.StatementNotions.WebsterWilliamson.WeilSystem
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Constant Weil sheaves on a quotient stack

The sections of a constant sheaf are the locally constant functions with values in a module. A
projective system of modules with an automorphism gives a constant Weil sheaf.

## Main definitions

* `WebsterWilliamson.Weil.constantSheaf S F R`: the constant sheaves on a quotient stack.
* `WebsterWilliamson.Weil.constantSystem S F θ`: the constant Weil sheaf with the Frobenius
  automorphism `θ`.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- The map of spectra that a morphism in the lisse-étale site induces. -/
def spectrumMap {p q : LisseEtale S F} (f : p ⟶ q) : C(PrimeSpectrum p.ring, PrimeSpectrum q.ring)
    where
  toFun := PrimeSpectrum.comap f.algHom.toRingHom

theorem isOpenMap_spectrumMap {p q : LisseEtale S F} {f : p ⟶ q} (hf : LisseEtale.IsEtale f) :
    IsOpenMap (spectrumMap f) := by
  let : Algebra q.ring p.ring := f.algHom.toRingHom.toAlgebra
  have : Algebra.Etale q.ring p.ring := hf
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R)

variable (S F) in
/-- The presheaf of the locally constant functions with values in a module. -/
def constantPresheaf : (LisseEtale S F)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj p := .of R (LocallyConstant (PrimeSpectrum p.unop.ring) M)
  map f := ModuleCat.ofHom (LocallyConstant.comapₗ R (spectrumMap f.unop))

theorem isSheaf_constantPresheaf :
    Presheaf.IsSheaf (lisseEtaleTopology S F) (constantPresheaf S F M) := by
  refine isSheaf_of_isSheaf_forget fun p T hT x hx ↦ ?_
  let x' {q : LisseEtale S F} (f : q ⟶ p) (hf : T f) :
    LocallyConstant (PrimeSpectrum q.ring) M := x f hf
  choose q f hf hf' Q hQ using hT
  have key {q' : LisseEtale S F} (g : q' ⟶ p) (hg : T g) (Q' : PrimeSpectrum q'.ring) :
      x' (f (spectrumMap g Q')) (hf _) (Q _) = x' g hg Q' := by
    obtain ⟨r, a, b, P, ha, hab, rfl, hP⟩ := (hf' (spectrumMap g Q')).exists_pullback Q' (Q _)
      (hQ (spectrumMap g Q')).symm
    rw [← hP]
    exact (DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum r.ring) M)
      (hx a b hg (hf _) hab) P).symm
  have hs : IsLocallyConstant fun P ↦ x' (f P) (hf P) (Q P) := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun P ↦ ?_
    obtain ⟨U, hU, hPU, hU'⟩ :=
      (IsLocallyConstant.iff_exists_open _).1 (x' (f P) (hf P)).isLocallyConstant (Q P)
    refine ⟨_, isOpenMap_spectrumMap (hf' P) U hU, ⟨Q P, hPU, hQ P⟩, ?_⟩
    rintro _ ⟨Q', hQ', rfl⟩
    exact (key _ (hf P) Q').trans (hU' Q' hQ')
  refine ⟨(⟨_, hs⟩ : LocallyConstant (PrimeSpectrum p.ring) M), fun q' g hg ↦
    LocallyConstant.ext fun Q' ↦ key g hg Q', fun t ht ↦ LocallyConstant.ext fun P ↦ ?_⟩
  let t' : LocallyConstant (PrimeSpectrum p.ring) M := t
  have h := DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum (q P).ring) M)
    (ht (f P) (hf P)) (Q P)
  exact (congrArg t' (hQ P)).symm.trans h

variable (S F R) in
/-- The constant sheaves on a quotient stack: the sections are the locally constant functions with
values in a module. -/
def constantSheaf : ModuleCat.{0} R ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) where
  obj M := ⟨constantPresheaf S F M, isSheaf_constantPresheaf M⟩
  map φ := ⟨{ app p := ModuleCat.ofHom (LocallyConstant.mapₗ R φ.hom) }⟩

/-- A constant sheaf is equal to its inverse image under an automorphism of `F`. -/
def conjConstantSheaf (σ : F ≃ₐ[k] F) :
    constantSheaf S F R ⋙ (LisseEtale.conj σ).sheafPushforwardContinuous _ _ _ ≅
      constantSheaf S F R :=
  NatIso.ofComponents (fun M ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents fun _ ↦ Iso.refl (ModuleCat.of R (LocallyConstant _ M))))

end

/-- The constant Weil sheaf with values in a projective system `M` of modules, on which the
geometric Frobenius automorphism acts by `θ`: the inverse image of the Weil sheaf on the spectrum of
the finite field that `M` and `θ` are.

See more: webster-williamson-geometric-construction-colored p.11
Convention: wider than the page, whose constant sheaf is the case `θ = 1` with `M` the quotients `O / ℓ ^ m` of the ring of integers `O` of a finite extension of `ℚ_ℓ`; with other `θ` these are its sheaves `a^*V`, as for the half Tate sheaf. -/
def constantSystem {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}
    (θ : Aut M) : WeilSystem S F R :=
  let φ := Functor.isoWhiskerLeft M (conjConstantSheaf _) ≪≫ Functor.isoWhiskerRight θ _
  ⟨⟨M ⋙ constantSheaf S F R, φ.hom⟩, φ.isIso_hom⟩

end WebsterWilliamson.Weil
