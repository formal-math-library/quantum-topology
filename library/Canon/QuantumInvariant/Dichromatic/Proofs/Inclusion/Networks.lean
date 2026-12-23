/-
Networks of coloured 4-simplices on copies of images under a full inclusion of ribbon categories.
-/
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterLabels
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterNetworks
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.FifteenJ

/-!
# Networks along a full inclusion

Let `F` be a fully faithful linear ribbon functor.  With the colours of the triangles isomorphic to
images of objects, the maps of the tetrahedra are those of the objects.  This keeps trace duals and
the values of networks, whatever the comparison maps of `F`.

## Main definitions

* `HandleCalculus.Inclusion.copyEquiv`: the identification of the maps of a tetrahedron.

## Main results

* `HandleCalculus.Inclusion.pairingDualBasis_copyEquiv`: trace duals.
* `HandleCalculus.Inclusion.networkValue_copyEquiv`: networks.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HandleCalculus.Inclusion

universe w v v' u u' t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

variable (k) in
/-- Maps between tensor products as maps between the tensor products of isomorphic copies of the
images. -/
def copyEquiv {X Y Z W : C} {X' Y' Z' W' : D} (eX : F.obj X ≅ X') (eY : F.obj Y ≅ Y')
    (eZ : F.obj Z ≅ Z') (eW : F.obj W ≅ W') : (X ⊗ Y ⟶ Z ⊗ W) ≃ₗ[k] (X' ⊗ Y' ⟶ Z' ⊗ W') :=
  ((LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩).trans
    (Linear.homCongr k (Functor.Monoidal.μIso F X Y).symm (Functor.Monoidal.μIso F Z W).symm)).trans
      (Linear.homCongr k (eX ⊗ᵢ eY) (eZ ⊗ᵢ eW))

/-- A copy is the conjugate of the image by the comparison maps and the isomorphisms. -/
theorem copyEquiv_apply {X Y Z W : C} {X' Y' Z' W' : D} (eX : F.obj X ≅ X') (eY : F.obj Y ≅ Y')
    (eZ : F.obj Z ≅ Z') (eW : F.obj W ≅ W') (f : X ⊗ Y ⟶ Z ⊗ W) :
    copyEquiv k F eX eY eZ eW f =
      Iso.homCongr (eX ⊗ᵢ eY) (eZ ⊗ᵢ eW) (μ F X Y ≫ F.map f ≫ δ F Z W) := by
  simp [copyEquiv, Linear.homCongr_apply, Iso.homCongr_apply]
  rfl

/-- Copies keep composites. -/
theorem copyEquiv_comp {X Y Z W U T : C} {X' Y' Z' W' U' T' : D} (eX : F.obj X ≅ X')
    (eY : F.obj Y ≅ Y') (eZ : F.obj Z ≅ Z') (eW : F.obj W ≅ W') (eU : F.obj U ≅ U')
    (eT : F.obj T ≅ T') (f : X ⊗ Y ⟶ Z ⊗ W) (g : Z ⊗ W ⟶ U ⊗ T) :
    copyEquiv k F eX eY eZ eW f ≫ copyEquiv k F eZ eW eU eT g =
      copyEquiv k F eX eY eU eT (f ≫ g) := by
  simp [copyEquiv_apply, Iso.homCongr_apply]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C] [MonoidalPreadditive D]
  [MonoidalLinear k D] [RightRigidCategory D] [BraidedCategory D] [Canon.RibbonCategory D]
  [Canon.IsFiniteSemisimpleSpherical k D] (hF : Canon.IsRibbonFunctor F)

include hF in
/-- Copies keep the scalars of traces. -/
theorem endScalar_catTrace_copyEquiv {X Y : C} {X' Y' : D} (eX : F.obj X ≅ X')
    (eY : F.obj Y ≅ Y') (f : X ⊗ Y ⟶ X ⊗ Y) :
    Canon.endScalar k (Canon.catTrace (copyEquiv k F eX eY eX eY f)) =
      Canon.endScalar k (Canon.catTrace f) := by
  rw [copyEquiv_apply, Canon.StateSum.scalar_catTrace_homCongr,
    ← hF.endScalar_catTrace_map (k := k) f]
  exact Canon.StateSum.scalar_catTrace_homCongr (Functor.Monoidal.μIso F X Y).symm (F.map f)

include hF in
/-- Trace duals of copies are the copies of trace duals. -/
theorem pairingDualBasis_copyEquiv {X Y Z W : C} {X' Y' Z' W' : D} (eX : F.obj X ≅ X')
    (eY : F.obj Y ≅ Y') (eZ : F.obj Z ≅ Z') (eW : F.obj W ≅ W') {κ : Type*} [Fintype κ]
    [DecidableEq κ] (b : Basis κ k (X ⊗ Y ⟶ Z ⊗ W)) (i : κ) :
    Canon.pairingDualBasis (Canon.StateSum.homTracePairing k (X' ⊗ Y') (Z' ⊗ W'))
        (Canon.StateSum.homTracePairing_flip_bijective k _ _)
        (b.map (copyEquiv k F eX eY eZ eW)) i =
      copyEquiv k F eZ eW eX eY (Canon.pairingDualBasis
        (Canon.StateSum.homTracePairing k (X ⊗ Y) (Z ⊗ W))
        (Canon.StateSum.homTracePairing_flip_bijective k _ _) b i) := by
  refine (Canon.eq_pairingDualBasis _ _ _ _ _ fun j => ?_).symm
  rw [← Canon.pairing_pairingDualBasis (Canon.StateSum.homTracePairing k (X ⊗ Y) (Z ⊗ W))
    (Canon.StateSum.homTracePairing_flip_bijective k _ _) b j i, Basis.map_apply]
  show Canon.endScalar k (Canon.catTrace _) = Canon.endScalar k (Canon.catTrace _)
  rw [copyEquiv_comp, endScalar_catTrace_copyEquiv F hF]

section Networks

variable {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}
  {b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : D}
  (e012 : F.obj a012 ≅ b012) (e013 : F.obj a013 ≅ b013) (e014 : F.obj a014 ≅ b014)
  (e023 : F.obj a023 ≅ b023) (e024 : F.obj a024 ≅ b024) (e034 : F.obj a034 ≅ b034)
  (e123 : F.obj a123 ≅ b123) (e124 : F.obj a124 ≅ b124) (e134 : F.obj a134 ≅ b134)
  (e234 : F.obj a234 ≅ b234)

include hF in
/-- The positive network on copies is the network. -/
theorem fifteenJPos_copyEquiv (g4 : a023 ⊗ a012 ⟶ a123 ⊗ a013)
    (g2 : a034 ⊗ a013 ⟶ a134 ⊗ a014) (g0 : a134 ⊗ a123 ⟶ a234 ⊗ a124)
    (f3 : a124 ⊗ a014 ⟶ a024 ⊗ a012) (f1 : a234 ⊗ a024 ⟶ a034 ⊗ a023) :
    Canon.StateSum.fifteenJPos k (copyEquiv k F e023 e012 e123 e013 g4)
      (copyEquiv k F e034 e013 e134 e014 g2) (copyEquiv k F e134 e123 e234 e124 g0)
      (copyEquiv k F e124 e014 e024 e012 f3) (copyEquiv k F e234 e024 e034 e023 f1) =
    Canon.StateSum.fifteenJPos k g4 g2 g0 f3 f1 := by
  simp only [copyEquiv_apply]
  rw [Canon.StateSum.fifteenJPos_congr e012 e013 e014 e023 e024 e034 e123 e124 e134 e234]
  exact fifteenJPos_map hF _ _ _ _ _

include hF in
/-- The negative network on copies is the network. -/
theorem fifteenJNeg_copyEquiv (g1 : a034 ⊗ a023 ⟶ a234 ⊗ a024)
    (g3 : a024 ⊗ a012 ⟶ a124 ⊗ a014) (f0 : a234 ⊗ a124 ⟶ a134 ⊗ a123)
    (f2 : a134 ⊗ a014 ⟶ a034 ⊗ a013) (f4 : a123 ⊗ a013 ⟶ a023 ⊗ a012) :
    Canon.StateSum.fifteenJNeg k (copyEquiv k F e034 e023 e234 e024 g1)
      (copyEquiv k F e024 e012 e124 e014 g3) (copyEquiv k F e234 e124 e134 e123 f0)
      (copyEquiv k F e134 e014 e034 e013 f2) (copyEquiv k F e123 e013 e023 e012 f4) =
    Canon.StateSum.fifteenJNeg k g1 g3 f0 f2 f4 := by
  simp only [copyEquiv_apply]
  rw [Canon.StateSum.fifteenJNeg_congr e012 e013 e014 e023 e024 e034 e123 e124 e134 e234]
  exact fifteenJNeg_map hF _ _ _ _ _

end Networks

variable {V : Type t} [DecidableEq V] [Fintype V] {M : Canon.OrientedCombinatorialFourManifold V}
  {jC : M.Simplex 2 → C} {jD : M.Simplex 2 → D} (e : ∀ σ, F.obj (jC σ) ≅ jD σ)

include hF in
/-- The network on copies is the network. -/
theorem networkValue_copyEquiv
    (U : ∀ τ, Canon.StateSum.UpSpace (fun X : C => X) jC τ)
    (T : ∀ τ, Canon.StateSum.DownSpace (fun X : C => X) jC τ) (ξ : M.Simplex 4) :
    Canon.StateSum.networkValue k (fun X : D => X) jD
        (fun τ => copyEquiv k F (e _) (e _) (e _) (e _) (U τ))
        (fun τ => copyEquiv k F (e _) (e _) (e _) (e _) (T τ)) ξ =
      Canon.StateSum.networkValue k (fun X : C => X) jC U T ξ := by
  unfold Canon.StateSum.networkValue
  split_ifs
  · exact fifteenJPos_copyEquiv F hF (e (ξ.triangle 0 1 2 (by decide)))
      (e (ξ.triangle 0 1 3 (by decide))) (e (ξ.triangle 0 1 4 (by decide)))
      (e (ξ.triangle 0 2 3 (by decide))) (e (ξ.triangle 0 2 4 (by decide)))
      (e (ξ.triangle 0 3 4 (by decide))) (e (ξ.triangle 1 2 3 (by decide)))
      (e (ξ.triangle 1 2 4 (by decide))) (e (ξ.triangle 1 3 4 (by decide)))
      (e (ξ.triangle 2 3 4 (by decide))) (U (ξ.face 4)) (U (ξ.face 2)) (U (ξ.face 0))
      (T (ξ.face 3)) (T (ξ.face 1))
  · exact fifteenJNeg_copyEquiv F hF (e (ξ.triangle 0 1 2 (by decide)))
      (e (ξ.triangle 0 1 3 (by decide))) (e (ξ.triangle 0 1 4 (by decide)))
      (e (ξ.triangle 0 2 3 (by decide))) (e (ξ.triangle 0 2 4 (by decide)))
      (e (ξ.triangle 0 3 4 (by decide))) (e (ξ.triangle 1 2 3 (by decide)))
      (e (ξ.triangle 1 2 4 (by decide))) (e (ξ.triangle 1 3 4 (by decide)))
      (e (ξ.triangle 2 3 4 (by decide))) (U (ξ.face 1)) (U (ξ.face 3)) (T (ξ.face 0))
      (T (ξ.face 2)) (T (ξ.face 4))

end HandleCalculus.Inclusion

end
