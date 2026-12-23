import Canon.Lemmas.ComplementaryLemmas.UnipotentDetLine
import Canon.FurtherNotions.BorelBundle.Sanity
import Canon.RepresentationTheory.GeometricLanglands.BunG.UnipotentDetLine

/-!
# Tests for the determinant line of a torus bundle

For a connected reductive group in characteristic zero and a smooth projective curve:

* If the determinant bundle is constant on `Bun_{N,F}` with some value, then the value is isomorphic
  to the determinant line of `F`. The line has rank one.
* For `GL₂` on the projective line, where `F` is a pair of line bundles, the torus acts on the line:
  for a suitable `F` every isomorphism with the constant bundle changes with the identification of a
  torus bundle with `F`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory ClassicalLanglands HopfAlgebra
  HopfAlgebra.GLTwoBorelTorus FurtherNotions.BorelBundle

namespace AlgebraicGeometry.UnipotentDetLineSanity

section Group

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H)
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {F : SchemeTorsor P.torusGroup C}

/-- **Uniqueness.** If the determinant bundle is constant on `Bun_{N,F}`, then its value is the
determinant line. -/
theorem nonempty_iso {M : (Spec (CommRingCat.of k)).Modules} [M.IsQuasicoherent]
    (e : BunNP.det P C F ≅ StackModule.const _ M) :
    Nonempty (M ≅ (BunNP.detLine hG P C F).1) := by
  obtain ⟨y, ⟨i⟩⟩ := FurtherNotions.BorelBundleSanity.exists_fixedTorusToGroup_iso hG F
  let f : (Bun.ofTorsor F).base ⟶ y.bundle.base := Bun.Hom.base i.hom
  have hf : f.left ≫ y.bundle.base.hom = 𝟙 _ := Over.w f
  let t : (Bun.detAdjoint H C).obj ((fixedTorusToGroup P C F).obj y) ≅
    (Scheme.Modules.pullback y.bundle.base.hom).obj M := StackModule.isoApp e y
  let g : (Scheme.Modules.pullback f.left).obj _ ≅ _ :=
    @asIso _ _ _ _ ((Bun.detAdjoint H C).map i.hom) ((Bun.detAdjoint H C).isIso_map i.hom)
  exact ⟨((Scheme.Modules.pullbackId _).app M).symm ≪≫
    (Scheme.Modules.pullbackCongr hf.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp _ _).app M).symm ≪≫
    (Scheme.Modules.pullback f.left).mapIso t.symm ≪≫ g⟩

/-- The determinant line has rank one. -/
theorem isLocallyFreeOfRank_detLine :
    Scheme.Modules.IsLocallyFreeOfRank 1 (BunNP.detLine hG P C F).1 :=
  (Bun.isLineBundle_normalisedDet (adjointComodule k H)
    (Scheme.Modules.isInvertible_unit C.left).isVectorBundle).isLocallyFree _

end Group

/-- **The action of the torus.** For `GL₂` on the projective line there are a pair `F` of line
bundles and two identifications of the torus bundle of one `B`-bundle with `F` at which every
isomorphism with the constant line differs. -/
theorem exists_iso_ne {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum (G k))] [IsSmoothProjectiveCurve (projectiveLine k).hom]
    (hG : IsReductive k (G k)) :
    ∃ (F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k))
      (y y' : (glTwo k).BunFixedTorus (projectiveLine k) F), y.bundle = y'.bundle ∧
        ∀ (_ : (BunNP.detLine hG (glTwo k) (projectiveLine k) F).1.IsQuasicoherent)
          (e : BunNP.det (glTwo k) (projectiveLine k) F ≅
            StackModule.const _ (BunNP.detLine hG (glTwo k) (projectiveLine k) F).1),
          ¬HEq (e.hom.app y) (e.hom.app y') := by
  obtain ⟨F, b, h, h', hh, hh', H⟩ := ComplementaryLemmas.exists_app_ne (k := k)
  exact ⟨F, ⟨b, h, hh⟩, ⟨b, h', hh'⟩, rfl, fun _ e he => H _ e (eq_of_heq he)⟩

end AlgebraicGeometry.UnipotentDetLineSanity

end
