/-
Adjoints of good arrows of a space presented as Tens.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedComparison
import Canon.Lemmas.BraidedDualizability.AdjointCorrector
import Canon.Lemmas.PrTensor.RigidTensClosure
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.OneCells.Adjoints

/-!
# Adjoints of good arrows

In the homotopy bicategory of a complete space equal classes of arrows give isomorphic
1-morphisms and composites of classes composites, so invertible classes give adjoint
equivalences. In a space presented as Tens an arrow which is, up to invertible arrows at both
ends, a bimodule category with enough compact projectives between cp-rigid tensor categories
thus has both adjoints, and they are of the same kind.

* `BraidedDualizability.RigidTensField.nonempty_iso_markedHom_of_homMk_eq`,
  `exists_markedHom_comp_iso`, `exists_equivalence_markedHom`: classes and 1-morphisms.
* `BraidedDualizability.RigidTensField.exists_adjunctions_of_good`: the adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.6.
-/

noncomputable section

universe v u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor PrTensorLemmas

namespace BraidedDualizability.RigidTensField

open Reading AdjointOne

section Classes

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y z : X.Obj}

/-- Arrows of one class give isomorphic 1-morphisms. -/
theorem nonempty_iso_markedHom_of_homMk_eq {a b : (X.homSpace x y).Obj}
    (h : hoCat.homMk a = hoCat.homMk b) :
    Nonempty ((markedHom hX x y).obj (hoCat.mk a) ≅ (markedHom hX x y).obj (hoCat.mk b)) :=
  ⟨(markedHom hX x y).mapIso
    (hoCat.nonempty_iso_of_isEquivalentObj (isEquivalentObj_of_homMk_eq hX h)).some⟩

/-- A composite of classes gives the composite 1-morphism. -/
theorem exists_markedHom_comp_iso (a : (X.homSpace x y).Obj) (b : (X.homSpace y z).Obj) :
    ∃ c : (X.homSpace x z).Obj, hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c ∧
      Nonempty ((markedHom hX x y).obj (hoCat.mk a) ≫ (markedHom hX y z).obj (hoCat.mk b) ≅
        (markedHom hX x z).obj (hoCat.mk c)) := by
  let E := sidesEquivalence hX x y z
  obtain ⟨t, ht⟩ := hoCat.mk_bijective.2 (E.inverse.obj (hoCat.mk a, hoCat.mk b))
  have i := E.functor.mapIso (eqToIso ht) ≪≫ E.counitIso.app (hoCat.mk a, hoCat.mk b)
  have h₁ : hoCat.homMk (objMap (X.compFirst x y z) t) = hoCat.homMk a :=
    hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace hX x y) ((CategoryTheory.Prod.fst _ _).mapIso i))
  have h₂ : hoCat.homMk (objMap (X.compSecond x y z) t) = hoCat.homMk b :=
    hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace hX y z) ((CategoryTheory.Prod.snd _ _).mapIso i))
  refine ⟨objMap (X.compComposite x y z) t, by rw [← h₁, ← h₂, hoCat.homMk_comp],
    ⟨(markedCompIsoApp hX _ _).symm ≪≫ (markedHom hX x z).mapIso
      ((compFunctor hX x y z).mapIso i.symm ≪≫ (compFunctorIso hX x y z).app (hoCat.mk t))⟩⟩

/-- An invertible class gives an adjoint equivalence. -/
theorem exists_equivalence_markedHom (i : hoCat.mk x ≅ hoCat.mk y) :
    ∃ (a : (X.homSpace x y).Obj) (b : (X.homSpace y x).Obj), hoCat.homMk a = i.hom ∧
      hoCat.homMk b = i.inv ∧
      Nonempty ((markedHom hX x y).obj (hoCat.mk a) ⊣ (markedHom hX y x).obj (hoCat.mk b)) ∧
      Nonempty ((markedHom hX y x).obj (hoCat.mk b) ⊣ (markedHom hX x y).obj (hoCat.mk a)) := by
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 i.hom
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 i.inv
  have key : ∀ {p q : X.Obj} (c : (X.homSpace p q).Obj) (d : (X.homSpace q p).Obj),
      hoCat.homMk c ≫ hoCat.homMk d = 𝟙 (hoCat.mk p) →
        Nonempty (𝟙 (markedObj hX p) ≅
          (markedHom hX p q).obj (hoCat.mk c) ≫ (markedHom hX q p).obj (hoCat.mk d)) := by
    intro p q c d h
    obtain ⟨e, he, ⟨j⟩⟩ := exists_markedHom_comp_iso hX c d
    exact ⟨((markedComparison hX).idIso p).symm ≪≫ (nonempty_iso_markedHom_of_homMk_eq hX
      ((hoCat.homMk_idHom p).trans (h.symm.trans he))).some ≪≫ j.symm⟩
  obtain ⟨η⟩ := key a b (by rw [ha, hb, i.hom_inv_id])
  obtain ⟨η'⟩ := key b a (by rw [ha, hb, i.inv_hom_id])
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η η'.symm
  let e' := Bicategory.Equivalence.mkOfAdjointifyCounit η' η.symm
  exact ⟨a, b, ha, hb, ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩,
    ⟨⟨e'.unit.hom, e'.counit.hom, e'.left_triangle_hom, e'.right_triangle_hom⟩⟩⟩

end Classes

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  (P : TensPresentation k A)

/-- The labelled bimodule categories of `RigidTens` have both adjoints. -/
theorem exists_adjunctions_one {C D : TensCat k} (M : BimodCatB C D) (hM : IsRigidTensOneCell M) :
    (∃ N : BimodCatB D C, IsRigidTensOneCell N ∧
      Nonempty ((markedHom P.complete _ _).obj (hoCat.mk (P.one M)) ⊣
        (markedHom P.complete _ _).obj (hoCat.mk (P.one N)))) ∧
    ∃ N : BimodCatB D C, IsRigidTensOneCell N ∧
      Nonempty ((markedHom P.complete _ _).obj (hoCat.mk (P.one N)) ⊣
        (markedHom P.complete _ _).obj (hoCat.mk (P.one M))) := by
  let K := markedComparison P.complete
  let i : (tensLabels P).Bicat K := ⟨C⟩
  let j : (tensLabels P).Bicat K := ⟨D⟩
  let f : i ⟶ j := centre (C := vectLoop C) (D := vectLoop D) M
  have hv := isCpRigid_moduleCat k
  have hf : IsRigid (cellOf P K f) := ⟨⟨hv, hv, hM.1⟩, ⟨hv, hv, hM.2.1⟩, hM.2.2⟩
  obtain ⟨⟨g, hg, ⟨h⟩⟩, g', hg', ⟨h'⟩⟩ := exists_adjunctions_label f hf
  exact ⟨⟨(cellOf P K g).toBimodCatB, ⟨hM.2.1, hM.1, hg.2.2⟩,
      ⟨((tensLabels P).transportData K).mapAdjunction h⟩⟩,
    (cellOf P K g').toBimodCatB, ⟨hM.2.1, hM.1, hg'.2.2⟩,
      ⟨((tensLabels P).transportData K).mapAdjunction h'⟩⟩

/-- **Adjoints of good arrows.** An arrow that is a bimodule category of `RigidTens` between
invertible arrows has both adjoints, of the same kind. -/
theorem exists_adjunctions_of_good {C D : TensCat k} {x y : (A.obj (1 : ℕ)).Obj}
    (a : hoCat.mk (P.obj C) ≅ hoCat.mk x) (b : hoCat.mk (P.obj D) ≅ hoCat.mk y)
    (c : ((A.obj (1 : ℕ)).homSpace x y).Obj) (M : BimodCatB C D) (hM : IsRigidTensOneCell M)
    (h : a.hom ≫ hoCat.homMk c = hoCat.homMk (P.one M) ≫ b.hom) :
    (∃ (c' : ((A.obj (1 : ℕ)).homSpace y x).Obj) (N : BimodCatB D C), IsRigidTensOneCell N ∧
      b.hom ≫ hoCat.homMk c' = hoCat.homMk (P.one N) ≫ a.hom ∧
      Nonempty ((markedHom P.complete x y).obj (hoCat.mk c) ⊣
        (markedHom P.complete y x).obj (hoCat.mk c'))) ∧
    ∃ (c' : ((A.obj (1 : ℕ)).homSpace y x).Obj) (N : BimodCatB D C), IsRigidTensOneCell N ∧
      b.hom ≫ hoCat.homMk c' = hoCat.homMk (P.one N) ≫ a.hom ∧
      Nonempty ((markedHom P.complete y x).obj (hoCat.mk c') ⊣
        (markedHom P.complete x y).obj (hoCat.mk c)) := by
  have hX := P.complete
  obtain ⟨a₁, a₂, ha₁, ha₂, ⟨p⟩, ⟨p'⟩⟩ := exists_equivalence_markedHom hX a
  obtain ⟨b₁, b₂, hb₁, hb₂, ⟨q⟩, ⟨q'⟩⟩ := exists_equivalence_markedHom hX b
  obtain ⟨d, hd, ⟨i⟩⟩ := exists_markedHom_comp_iso hX a₂ (P.one M)
  obtain ⟨e, he, ⟨j⟩⟩ := exists_markedHom_comp_iso hX d b₁
  obtain ⟨l⟩ := nonempty_iso_markedHom_of_homMk_eq hX (a := e) (b := c) (by
    rw [← he, ← hd, ha₂, hb₁, Category.assoc, ← h, Iso.inv_hom_id_assoc])
  let I := Bicategory.whiskerRightIso i _ ≪≫ j ≪≫ l
  have back : ∀ N : BimodCatB D C,
      ∃ c' : ((A.obj (1 : ℕ)).homSpace y x).Obj,
        b.hom ≫ hoCat.homMk c' = hoCat.homMk (P.one N) ≫ a.hom ∧
        Nonempty ((markedHom hX y _).obj (hoCat.mk b₂) ≫
          ((markedHom hX _ _).obj (hoCat.mk (P.one N)) ≫ (markedHom hX _ x).obj (hoCat.mk a₁)) ≅
            (markedHom hX y x).obj (hoCat.mk c')) := fun N => by
    obtain ⟨d', hd', ⟨i'⟩⟩ := exists_markedHom_comp_iso hX (P.one N) a₁
    obtain ⟨e', he', ⟨j'⟩⟩ := exists_markedHom_comp_iso hX b₂ d'
    exact ⟨e', by rw [← he', ← hd', hb₂, ha₁, Iso.hom_inv_id_assoc],
      ⟨Bicategory.whiskerLeftIso _ i' ≪≫ j'⟩⟩
  obtain ⟨⟨N, hN, ⟨r⟩⟩, N', hN', ⟨r'⟩⟩ := exists_adjunctions_one P M hM
  obtain ⟨c₁, hc₁, ⟨J⟩⟩ := back N
  obtain ⟨c₂, hc₂, ⟨J'⟩⟩ := back N'
  obtain ⟨s⟩ := ThreeCells.nonempty_adjunction_of_iso_left ((p'.comp r).comp q) I
  obtain ⟨s'⟩ := ThreeCells.nonempty_adjunction_of_iso_left (q'.comp (r'.comp p)) J'
  obtain ⟨t'⟩ := ThreeCells.nonempty_adjunction_of_iso_right s' I
  exact ⟨⟨c₁, N, hN, hc₁, ThreeCells.nonempty_adjunction_of_iso_right s J⟩,
    c₂, N', hN', hc₂, ⟨t'⟩⟩

end BraidedDualizability.RigidTensField

end
