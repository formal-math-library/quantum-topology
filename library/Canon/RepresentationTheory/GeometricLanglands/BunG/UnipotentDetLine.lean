import Canon.Lemmas.ComplementaryLemmas.ConstantDeterminant

/-!
# The determinant line of a torus bundle

Let `B` be a Borel subgroup of a reductive group `G`, with maximal torus `T` and unipotent radical
`N`, and let `F` be a `T`-bundle on a curve. The fibre `Bun_{N,F}` of `Bun_B → Bun_T` at `F` maps to
`Bun_G`: a `B`-bundle goes to the `G`-bundle that it induces along the inclusion `B → G`. Along this
map the determinant bundle of `Bun_G` is constant, with a line as its value.

## Main definitions

* `AlgebraicGeometry.BunNP.detLine hG P C F`: the line.
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands HopfAlgebra FurtherNotions.BorelBundle

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The inverse image on `Bun_{N,F}` of the determinant bundle of `Bun_G`. -/
def BunNP.det (P : BorelTorus k H X) (C : Over (Spec (CommRingCat.of k)))
    (F : SchemeTorsor P.torusGroup C) : StackModule (fixedTorusToGroup P C F ⋙ Bun.toBase) :=
  (Bun.detAdjoint H C).pullback (fixedTorusToGroup P C F)

/-- The line `l_{G,N_F}` of a `T`-bundle `F` on a smooth projective curve `C`, for a connected
reductive group `G` in characteristic zero. On `Bun_{N,F}` the inverse image of the determinant
bundle of `Bun_G` is constant, and this is its value: the determinant bundle at the `G`-bundle
induced from `F`.

See more: glc-i-construction-functor p.10; glc-ii-kac-moody-fle p.97
Catalogue: rt-con-stack-bun-n-p-t-line-l-g-n-p-t. -/
def BunNP.detLine [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    (P : BorelTorus k H X) (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (F : SchemeTorsor P.torusGroup C) :
    { l : (Spec (CommRingCat.of k)).Modules //
      ∃ _ : l.IsQuasicoherent, Nonempty (BunNP.det P C F ≅ StackModule.const _ l) } :=
  ⟨(Bun.detAdjoint H C).obj ((torusToGroup P C).obj (Bun.ofTorsor F)),
    (Bun.detAdjoint H C).isQuasicoherent _,
    ComplementaryLemmas.nonempty_pullback_iso_const_of_comp _ (fixedWithInduced_comp_toBunGroup hG P F)
      (FurtherNotions.nonempty_detAdjoint_fibre_iso hG P C F).some
      (ComplementaryLemmas.nonempty_detRestriction_obj_iso hG P C F).some⟩

end AlgebraicGeometry

end
