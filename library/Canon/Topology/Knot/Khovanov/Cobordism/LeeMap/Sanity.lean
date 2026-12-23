/-
Tests for the maps that link cobordisms induce on Lee homology.
-/
import Canon.BarNatan.MovieHomology.Sanity
import Canon.Lemmas.AdditionalLemmas.LeeMap.CodeHomology

/-!
# The maps of link cobordisms on Lee homology: tests

The values of Lee's field theory on the two discs and on the two pairs of pants are the four maps of
the source, and two handles act as the multiplication by `4`, where Khovanov's theory has zero.  The
cobordism maps are functorial: a movie without steps induces the identity and movies played one
after the other induce the composite.  A sphere induces zero and a torus the multiplication by `2`,
and these maps of the empty diagram are different.  A Reidemeister move induces an isomorphism.
The homology groups are the Lee homology groups of the codes of the diagrams.
-/

noncomputable section

namespace AdditionalLemmas

open BarNatan CategoryTheory KhovanovHomologySanity MovieSanity
open scoped ChangeOfRings TensorProduct

/-! ### The field theory -/

/-- A combination of pure tensors of `v₊` and `v₋` with integral coefficients, as a vector of Lee's
theory. -/
def ofInt {O : Smoothing 0} (v : Finset O.Loop → ℤ) : leeTQFT.obj (Cob3l.of O) :=
  (1 : ℚ) ⊗ₜ[ℤ, Int.castRingHom ℚ] v

/-- A surface acts by its matrix in the bases of pure tensors. -/
theorem leeTQFT_map_apply {O O' : Smoothing 0} (C : Cobordism O O') (v : Finset O.Loop → ℤ) :
    leeTQFT.map (Cob3l.homMk C) (ofInt v) = ofInt fun S' => ∑ S, v S * C.parityEntry S S' :=
  (ModuleCat.ExtendScalars.map_tmul (Int.castRingHom ℚ) (parityFunctor.map (Cob3l.homMk C))
    (1 : ℚ) v).trans (congrArg ofInt (funext fun S' => parityFunctor_map_homMk C v S'))

/-- The birth of a circle is `ι′ : 1 ↦ v₊`. -/
theorem leeTQFT_map_birth : leeTQFT.map (Cob3l.homMk birth) (ofInt one) = ofInt vPlus :=
  (leeTQFT_map_apply _ _).trans (congrArg ofInt (funext (by decide)))

/-- The death of a circle is `ε′ : v₊ ↦ 0, v₋ ↦ 1`. -/
theorem leeTQFT_map_death :
    leeTQFT.map (Cob3l.homMk death) (ofInt vPlus) = ofInt 0 ∧
      leeTQFT.map (Cob3l.homMk death) (ofInt vMinus) = ofInt one :=
  ⟨(leeTQFT_map_apply _ _).trans (congrArg ofInt (funext (by decide))),
    (leeTQFT_map_apply _ _).trans (congrArg ofInt (funext (by decide)))⟩

/-- Two circles merge by `m′`: `v₊` is the unit and `v₋ ⊗ v₋ ↦ v₊`. -/
theorem leeTQFT_map_merge (a b : Bool) :
    leeTQFT.map (Cob3l.homMk merge) (ofInt (tensor a b)) =
      ofInt (if a = b then vPlus else vMinus) := by
  refine (leeTQFT_map_apply _ _).trans (congrArg ofInt (funext ?_))
  revert a b
  decide

/-- A circle splits by `Δ′ : v₊ ↦ v₊ ⊗ v₋ + v₋ ⊗ v₊, v₋ ↦ v₋ ⊗ v₋ + v₊ ⊗ v₊`. -/
theorem leeTQFT_map_split :
    leeTQFT.map (Cob3l.homMk split) (ofInt vPlus) =
        ofInt (tensor false true + tensor true false) ∧
      leeTQFT.map (Cob3l.homMk split) (ofInt vMinus) =
        ofInt (tensor true true + tensor false false) :=
  ⟨(leeTQFT_map_apply _ _).trans (congrArg ofInt (funext (by decide))),
    (leeTQFT_map_apply _ _).trans (congrArg ofInt (funext (by decide)))⟩

/-- A handle is twice the multiplication by `v₋`, so two handles are the multiplication by `4`. -/
theorem leeTQFT_map_handle :
    leeTQFT.map (Cob3l.homMk handle) (ofInt vPlus) = ofInt (2 • vMinus) ∧
      leeTQFT.map (Cob3l.homMk handle) (ofInt vMinus) = ofInt (2 • vPlus) :=
  ⟨(leeTQFT_map_apply _ _).trans (congrArg ofInt (funext (by decide))),
    (leeTQFT_map_apply _ _).trans (congrArg ofInt (funext (by decide)))⟩

/-- A closed component of genus `g` multiplies the map of a surface by `0` if `g` is even, and by
`2 ^ g` if `g` is odd. -/
theorem leeTQFT_map_addClosed {O O' : Smoothing 0} (C : Cobordism O O') (g : ℕ) :
    leeTQFT.map (Cob3l.homMk (C.addClosed g)) =
      (if g % 2 = 1 then 2 ^ g else 0 : ℤ) • leeTQFT.map (Cob3l.homMk C) := by
  have h : parityFunctor.map (Cob3l.homMk (C.addClosed g)) =
      (if g % 2 = 1 then 2 ^ g else 0 : ℤ) • parityFunctor.map (Cob3l.homMk C) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun S' => ?_)
    refine (parityFunctor_map_homMk _ v S').trans (Eq.trans ?_
      (congrArg (_ * ·) (parityFunctor_map_homMk C v S')).symm)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact (congrArg (_ * ·) (C.parityEntry_cons_closed g S S')).trans (mul_left_comm _ _ _)
  have : (ModuleCat.extendScalars.{0} (Int.castRingHom ℚ)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ)).left_adjoint_additive
  exact (congrArg (ModuleCat.extendScalars (Int.castRingHom ℚ)).map h).trans
    ((ModuleCat.extendScalars (Int.castRingHom ℚ)).map_zsmul)

/-! ### The cobordism maps -/

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))

/-- The maps go between the Lee homology groups `Kh′` of the codes of the diagrams. -/
theorem nonempty_leeHomologyDegree_linearEquiv (X : OrientedTangleDiagram []) (r : ℤ) :
    Nonempty ((homology leeTQFT r).obj
        ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩ ≃ₗ[ℚ]
      KhovanovB.leeHomologyDegree X.toCode.1 X.toCode.2 r) :=
  nonempty_homology_leeTQFT_linearEquiv X (so X) r

/-- The product cobordism, a movie without steps, induces the identity. -/
theorem leeCobordismMap_nil (X : OrientedTangleDiagram []) (r : ℤ) :
    leeCobordismMap so (Movie.nil X) r = 𝟙 _ :=
  MovieHomologySanity.homologyMap_nil leeTQFT so X r

attribute [local instance] movieQuiver in
/-- Movies played one after the other induce the composite. -/
theorem leeCobordismMap_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (n : Movie Y Z)
    (r : ℤ) : leeCobordismMap so (m.comp n) r = leeCobordismMap so m r ≫ leeCobordismMap so n r :=
  MovieHomologySanity.homologyMap_comp leeTQFT so m n r

/-- A circle that is born and dies, a sphere, induces zero. -/
theorem leeCobordismMap_sphere (b : Bool) (r : ℤ) : leeCobordismMap so (sphere b) r = 0 :=
  MovieHomologySanity.homologyMap_sphere leeTQFT so b r

/-- A circle that is born, splits, merges again and dies, a torus, induces the multiplication by
`2`. -/
theorem leeCobordismMap_torus (a : Bool) (r : ℤ) :
    leeCobordismMap so (torus a) r = (2 : ℤ) • 𝟙 _ :=
  MovieHomologySanity.homologyMap_torus leeTQFT so a r

/-- The first Reidemeister move that removes a curl from a circle induces an isomorphism. -/
theorem isIso_leeCobordismMap_uncurl (b a : Bool) (r : ℤ) :
    IsIso (leeCobordismMap so (single (uncurlStep b a)) r) :=
  (MovieHomologySanity.homologyMap_uncurl leeTQFT so b a).1 r

/-- On the Lee homology of a diagram without crossings, in degree `0`, the product cobordism does
not induce zero, and neither does a multiple of it by an integer other than `0`. -/
theorem zsmul_leeCobordismMap_nil_ne_zero {X : OrientedTangleDiagram []} (hX : X.numCrossings = 0)
    {n : ℤ} (hn : n ≠ 0) : n • leeCobordismMap so (Movie.nil X) 0 ≠ 0 := by
  intro h
  obtain ⟨a, i, p, hip⟩ :=
    exists_retract_homology_of_crossingless leeTQFT hX Fin.instLinearOrder (so X)
  have h1 : n • 𝟙 (leeTQFT.obj (Cob3l.of (X.smoothing a))) = 0 := by
    have h2 := congrArg (fun f => i ≫ f ≫ p) h
    simp only [leeCobordismMap_nil, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Limits.zero_comp, Limits.comp_zero] at h2
    rwa [hip] at h2
  let v : ℚ ⊗[ℤ] (Finset (X.smoothing a).Loop → ℤ) := 1 ⊗ₜ Pi.single ∅ 1
  have h2 : n • v = 0 := congrArg (fun f : leeTQFT.obj (Cob3l.of (X.smoothing a)) ⟶
    leeTQFT.obj (Cob3l.of (X.smoothing a)) => f.hom v) h1
  let e := TensorProduct.piScalarRight ℤ ℚ ℚ (Finset (X.smoothing a).Loop)
  have h3 : n • e v ∅ = e 0 ∅ := by rw [← h2, map_zsmul, Pi.smul_apply]
  simp [e, v, hn] at h3

end AdditionalLemmas

end
