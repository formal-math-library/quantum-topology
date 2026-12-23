import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterLines
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.Lemmas.StatementNotions.InducedBundle.AssociatedBundle
import Canon.Lemmas.StatementNotions.InducedBundle.Identity
import Canon.Lemmas.StatementNotions.InducedBundle.ProjectiveLine
import Canon.Lemmas.StatementNotions.InducedBundle.TrivialFamily
import Canon.StatementNotions.InducedBundle

/-!
# Tests for the extension of the structure group

* A family maps to the induced one, equivariantly and naturally, and this determines it.
* The identity induces a functor isomorphic to the identity, and composites induce composites.
* Trivial families go to trivial families, and transition functions `σ` to `φ ∘ σ`. The trivial
  homomorphism makes every family trivial.
* The vector bundle of a representation `V` associated with the induced bundle is that of the bundle
  and the restriction of `V`. For the multiplicative group `z ↦ zⁿ` takes a line bundle to its
  `n`-th power; on the projective line the bundles that it makes of `𝒪(1)` are pairwise different.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard SatakeTheory.Tori
open AlgebraicGeometry.Scheme (LineClass)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace StatementNotions.InducedBundleSanity

section General

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {C : Over B} (φ : G ⟶ G')
  [IsMonHom φ] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- The map of a family to the induced one. -/
def toInduced (a : Bun C G) : a.torsor.tot ⟶ ((inducedBundle C φ).obj a).torsor.tot :=
  toInducedAlong φ a.torsor

/-- The map to the induced family lies over the same base. -/
theorem toInduced_proj (a : Bun C G) :
    toInduced φ a ≫ ((inducedBundle C φ).obj a).torsor.proj = a.torsor.proj :=
  toInducedAlong_proj φ a.torsor

/-- The map to the induced family is equivariant along the homomorphism. -/
theorem act_toInduced (a : Bun C G) :
    a.torsor.act ≫ toInduced φ a = lift (fst _ _ ≫ toInduced φ a) (snd _ _ ≫ φ) ≫
      ((inducedBundle C φ).obj a).torsor.act :=
  act_toInducedAlong φ a.torsor

/-- The maps to the induced families are natural. -/
theorem toInduced_naturality {a b : Bun C G} (f : a ⟶ b) :
    toInduced φ a ≫ ((inducedBundle C φ).map f).map.hom = f.map.hom ≫ toInduced φ b :=
  toInducedAlong_inducedMapOver f.map

/-- A map of a family to a family of `G'`-torsors that is equivariant along the homomorphism comes
from exactly one morphism of the induced family. -/
theorem existsUnique_hom (a : Bun C G) (b : Bun C G') (g : a.base ⟶ b.base)
    (h : a.torsor.tot ⟶ b.torsor.tot) (hp : h ≫ b.torsor.proj = a.torsor.proj ≫ (C ◁ g))
    (ha : a.torsor.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ φ) ≫ b.torsor.act) :
    ∃! e : (inducedBundle C φ).obj a ⟶ b, e.base = g ∧ toInduced φ a ≫ e.map.hom = h := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, hu⟩ := existsUnique_induced_desc φ (toInducedAlong φ a.torsor)
    (toInducedAlong_proj φ a.torsor) (act_toInducedAlong φ a.torsor) h hp ha
  refine ⟨⟨g, ⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩⟩, ⟨rfl, h₁⟩, ?_⟩
  rintro ⟨g', m⟩ ⟨rfl, hm⟩
  exact Bun.Hom.ext' rfl (hu m.hom ⟨hm, m.isPullback.w, m.act_hom⟩)

/-- The identity of the group induces a functor isomorphic to the identity over the test schemes. -/
theorem exists_iso_id [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    ∃ e : 𝟭 (Bun C G) ≅ inducedBundle C (𝟙 G), ∀ a, Bun.Hom.base (e.hom.app a) = 𝟙 a.base :=
  exists_iso_inducedBundle_id

/-- A composite of homomorphisms induces a functor isomorphic to the composite over the test
schemes. -/
theorem exists_iso_comp {G'' : Over B} [GrpObj G''] (ψ : G' ⟶ G'') [IsMonHom ψ]
    [IsAffineHom G''.hom] [Flat G''.hom] [LocallyOfFinitePresentation G''.hom] :
    ∃ e : inducedBundle C (φ ≫ ψ) ≅ inducedBundle C φ ⋙ inducedBundle C ψ,
      ∀ a, Bun.Hom.base (e.hom.app a) = 𝟙 a.base := by
  have h (a : Bun C G) := SatakeTheory.Tori.exists_inducedComposite φ ψ a.torsor
    (show C ◁ 𝟙 a.base = 𝟙 _ by simp)
  choose m hm using h
  let t (a : Bun C G) : (inducedBundle C (φ ≫ ψ)).obj a ⟶
      (inducedBundle C φ ⋙ inducedBundle C ψ).obj a := ⟨𝟙 a.base, m a⟩
  have (a : Bun C G) : IsIso (t a) := isIso_of_isIso_base _ (inferInstanceAs (IsIso (𝟙 a.base)))
  have h₁ {a b : Bun C G} (f : a ⟶ b) : (inducedMapOver (φ ≫ ψ) f.map).compOver (m b)
        (f' := C ◁ f.base) (by simp) =
      (m a).compOver (inducedMapOver ψ (inducedMapOver φ f.map)) (by simp) := by
    refine SatakeTheory.Tori.mapOver_ext_of_induced (φ ≫ ψ) ?_
    change _ ≫ _ ≫ _ = _ ≫ _ ≫ _
    rw [toInducedAlong_inducedMapOver_assoc, hm b, reassoc_of% hm a, toInducedAlong_inducedMapOver,
      toInducedAlong_inducedMapOver_assoc]
  exact ⟨NatIso.ofComponents (fun a => asIso (t a)) fun {a b} f => Bun.Hom.ext'
    ((Category.comp_id f.base).trans (Category.id_comp f.base).symm)
    (congrArg MapOver.hom (h₁ f)), fun a => rfl⟩

/-- **Transition functions.** Trivial families go to trivial families, and the map of trivial
families given by a function `σ` with values in `G` goes to the one given by `φ ∘ σ`. -/
theorem exists_iso_trivial [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    ∃ e : ∀ S : Over B, (inducedBundle C φ).obj ⟨S, .trivial G (C ⊗ S)⟩ ≅
        ⟨S, .trivial G' (C ⊗ S)⟩,
      (∀ S, Bun.Hom.base (e S).hom = 𝟙 S) ∧ ∀ {S' S : Over B} (f : S' ⟶ S) (σ : C ⊗ S' ⟶ G),
        (inducedBundle C φ).map (Bun.translation f σ) ≫ (e S).hom =
          (e S').hom ≫ Bun.translation f (σ ≫ φ) :=
  exists_iso_inducedAlong_trivial φ

/-- Along the trivial homomorphism every family becomes trivial. -/
theorem nonempty_iso_trivial (a : Bun C G) :
    Nonempty ((inducedBundle C (toUnit G ≫ MonObj.one : G ⟶ G')).obj a ≅
      ⟨a.base, .trivial G' (C ⊗ a.base)⟩) := by
  have h (T : Over B) : toUnit T ≫ (MonObj.one : 𝟙_ _ ⟶ G') = 1 := rfl
  obtain ⟨e, ⟨he, -⟩, -⟩ := existsUnique_hom (toUnit G ≫ MonObj.one : G ⟶ G') a
    ⟨a.base, .trivial G' (C ⊗ a.base)⟩ (𝟙 _) (lift a.torsor.proj 1)
    (by rw [whiskerLeft_id, Category.comp_id]; exact lift_fst _ _) (by
      rw [comp_toUnit_assoc, h]
      change a.torsor.act ≫ lift a.torsor.proj 1 =
        lift (fst a.torsor.tot G ≫ lift a.torsor.proj 1) 1 ≫
          lift (fst ((C ⊗ a.base) ⊗ G') G' ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
      apply CartesianMonoidalCategory.hom_ext
      · simpa using a.torsor.act_proj
      · simp [MonObj.comp_mul, MonObj.comp_one])
  exact ⟨@asIso _ _ _ _ e (isIso_of_isIso_base e (he.symm ▸ inferInstanceAs (IsIso (𝟙 a.base))))⟩

end General

section Field

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

/-- **Associated vector bundles.** For a homomorphism of affine groups `Spec H' ⟶ Spec H` the vector
bundle of a representation `V` associated with the induced bundle is that of the bundle and the
restriction of `V`. -/
theorem nonempty_associatedBundle_iso {H H' : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')
    (a : Bun C ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))))
    (V : FDComod.{u, u} k H) :
    Nonempty
      (((inducedBundle C (algHomEquivSpec (π : H →ₐ[k] H'))).obj a).torsor.associatedBundle V ≅
        a.torsor.associatedBundle (V.restrict π.toCoalgHom)) :=
  nonempty_associatedBundle_inducedAlong π a.torsor V

/-- **Powers of line bundles.** The homomorphism `z ↦ zⁿ` of the multiplicative group takes a line
bundle to its `n`-th power. -/
theorem mk_characterLine_power (a : Bun C (multiplicativeGroup k)) (n : ℤ) :
    LineClass.mk _ ((inducedBundle C (power k n)).obj a).torsor.isInvertible_characterLine =
      LineClass.mk _ a.torsor.isInvertible_characterLine ^ n :=
  lineClassAlong_power a.torsor n

/-- On affine test schemes it is the map `bunStackMap` of stacks over algebras. -/
theorem obj_bunPoint {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G'] (φ : G ⟶ G')
    [IsMonHom φ] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
    (A : BunPoint C G) :
    (inducedBundle C φ).obj ⟨(algSpec (CommRingCat.of k)).obj (Opposite.op A.algebra), A.torsor⟩ =
      ⟨_, ((bunStackMap C φ).obj A).torsor⟩ :=
  rfl

end Field

/-- **The line bundle `𝒪(1)` on the projective line** goes along the powers `z ↦ zⁿ` to pairwise
non-isomorphic bundles. -/
theorem exists_projectiveLine (k : Type) [Field k] :
    ∃ a : Bun (projectiveLine k) (multiplicativeGroup k),
      Nonempty (a.torsor.characterLine ≅
        (Scheme.Modules.pullback (fst (projectiveLine k) _).left).obj
          ((projectiveSpaceChartData 1 k).twist 1)) ∧
      ∀ m n : ℤ,
        Nonempty ((inducedBundle _ (power k m)).obj a ≅ (inducedBundle _ (power k n)).obj a) →
          m = n := by
  let X := projectiveLine k
  let hN := isInvertible_twist (projectiveSpaceChartData 1 k) 1
  let c : X.left.LineClass := LineClass.mk _ hN
  have hc : Function.Injective fun n : ℤ => c ^ n :=
    injective_zpow_iff_not_isOfFinOrder.2 fun h => by
      obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact pow_mk_twist_ne_one k n h
  obtain ⟨P, ⟨i⟩⟩ := exists_characterLine_iso (k := k) (Y := X ⊗ 𝟙_ _)
    (hN.pullback (fst X (𝟙_ _)).left)
  have hP : LineClass.mk _ P.isInvertible_characterLine = LineClass.along (fst X (𝟙_ _)) c :=
    LineClass.mk_eq_mk_iff.2 ⟨i⟩
  refine ⟨⟨𝟙_ _, P⟩, ⟨i⟩, fun m n ⟨u⟩ => hc ?_⟩
  let b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝟙_ _ := Bun.Hom.base u.hom
  have hb : X ◁ b = 𝟙 (X ⊗ 𝟙_ _) := by rw [toUnit_unique b (𝟙 _), whiskerLeft_id]
  have hu : LineClass.mk _ (inducedAlong (power k m) P).isInvertible_characterLine =
      LineClass.along (X ◁ b)
        (LineClass.mk _ (inducedAlong (power k n) P).isInvertible_characterLine) :=
    mk_characterLine_of_mapOver u.hom.map
  have h : LineClass.mk _ P.isInvertible_characterLine ^ m =
      LineClass.mk _ P.isInvertible_characterLine ^ n := by
    rw [← mk_characterLine_power ⟨𝟙_ _, P⟩ m, ← mk_characterLine_power ⟨𝟙_ _, P⟩ n]
    rw [hb] at hu
    exact hu.trans (LineClass.pullback_id _)
  let s : X ⟶ X ⊗ 𝟙_ _ := lift (𝟙 X) (toUnit X)
  have hs : LineClass.pullback s.left (LineClass.mk _ P.isInvertible_characterLine) = c := by
    rw [hP]
    refine (LineClass.along_along s (fst X (𝟙_ _)) c).trans ?_
    rw [lift_fst]
    exact LineClass.pullback_id c
  have hd (d : ℤ) : LineClass.pullback s.left (LineClass.mk _ P.isInvertible_characterLine ^ d) =
      c ^ d := by
    rw [map_zpow, hs]
  exact (hd m).symm.trans ((congrArg _ h).trans (hd n))

end StatementNotions.InducedBundleSanity

end
