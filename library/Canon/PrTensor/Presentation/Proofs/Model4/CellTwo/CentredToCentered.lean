import Canon.BraidedDualizability.Base.Proofs.Centered
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeHom
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeSystemTransport
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.UncodedCrossing

/-!
# Every centred collage on an edge comes from a centered bimodule category

A centred collage on `[1]` whose ends are compared, by identities of collages, with those of two
central algebras is a coded bimodule category with two centered crossings between the coded
central functors. Seen over the algebras themselves these make it a centered bimodule category, and
encoding is an equivalence of centred collages with the given comparisons at both ends.

## Main results

* `BraidedDualizability.BrTensModel.exists_centeredCollage_equivalence`: centred bimodule
  categories are, up to equivalence, all the centred collages on an edge.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Simplicial
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal bimoduleCategory
  brBraided carrier_monoidalPreadditive carrier_monoidalLinear
  leftFunctorMonoidal rightFunctorMonoidal algLeftMonoidal algRightMonoidal

variable {k : Type u} [Field k]

section Coded

variable {X : PrTensor.BrTensCat k} {S T : Canon.TensorCat.{u, u, u + 1} k} {N : PrCode k}
  [MonoidalLeftAction (TensorCat.code S).Obj N.Obj]
  [MonoidalRightAction (TensorCat.code T).Obj N.Obj]
  [BimoduleCategory k (TensorCat.code S).Obj (TensorCat.code T).Obj N.Obj]
  [IsCocontinuousBimodule (TensorCat.code S).Obj (TensorCat.code T).Obj N.Obj]
  {L : X.carrier ⥤ Center S.carrier} [L.Monoidal] {R : X.carrier ⥤ Center T.carrier} [R.Monoidal]

/-- The comparison of a functor to a centre, decoded and pushed to a code, with the pushed
functor. -/
abbrev encodePushIso (L : X.carrier ⥤ Center S.carrier) :
    brEncode X ⋙ brDecode X ⋙ L ⋙ codePush S ≅ L ⋙ codePush S :=
  Functor.isoWhiskerRight (brEncodeDecodeIso X) (L ⋙ codePush S)

/-- The comparison is monoidal. -/
instance (L : X.carrier ⥤ Center S.carrier) [L.Monoidal] :
    NatTrans.IsMonoidal (encodePushIso L).hom := by
  have h := NatTrans.IsMonoidal.tensor (τ := (brEncodeDecodeIso X).hom)
  have h₀ := NatTrans.IsMonoidal.unit (τ := (brEncodeDecodeIso X).hom)
  refine ⟨?_, fun a b ↦ ?_⟩
  · change ((ε (L ⋙ codePush S) ≫ (L ⋙ codePush S).map (ε (brDecode X))) ≫
      (L ⋙ codePush S).map ((brDecode X).map (ε (brEncode X)))) ≫
        (L ⋙ codePush S).map ((brEncodeDecodeIso X).hom.app (𝟙_ X.carrier)) = ε (L ⋙ codePush S)
    simp only [Category.assoc, ← Functor.map_comp]
    erw [← Category.assoc (ε (brDecode X)), h₀]
    exact (congrArg (_ ≫ ·) ((L ⋙ codePush S).map_id _)).trans (Category.comp_id _)
  · change ((μ (L ⋙ codePush S) _ _ ≫ (L ⋙ codePush S).map (μ (brDecode X) _ _)) ≫
      (L ⋙ codePush S).map ((brDecode X).map (μ (brEncode X) a b))) ≫
        (L ⋙ codePush S).map ((brEncodeDecodeIso X).hom.app (a ⊗ b)) =
      ((L ⋙ codePush S).map ((brEncodeDecodeIso X).hom.app a) ⊗ₘ
        (L ⋙ codePush S).map ((brEncodeDecodeIso X).hom.app b)) ≫ μ (L ⋙ codePush S) a b
    simp only [Category.assoc, ← Functor.map_comp]
    erw [← Category.assoc (μ (brDecode X) _ _), h, Category.comp_id,
      ← μ_natural (L ⋙ codePush S)]
    rfl

/-- Crossings over the code of a braided tensor category and of two tensor categories give
centered crossings over the categories themselves. -/
theorem IsCenteredCrossing.uncodedPush
    {e : ∀ (a : BrCode X) (m : N.Obj),
      ((brDecode X ⋙ L ⋙ codePush S).obj a).1 ⊙ₗ m ≅
        m ⊙ᵣ ((brDecode X ⋙ R ⋙ codePush T).obj a).1}
    (he : IsCenteredCrossing k N.Obj (brDecode X ⋙ L ⋙ codePush S) (brDecode X ⋙ R ⋙ codePush T)
      e) :
    IsCenteredCrossing k (TensorCatBimodule.ofCode S T N).carrier L R
      (uncodedCrossing (encodePushIso L) (encodePushIso R) e) :=
  he.uncoded

/-- Encoding the bimodule category of a coded one carries a crossing to the coded crossing of
the uncoded one. -/
theorem carriesCrossing_encodeOfCode
    {e : ∀ (a : BrCode X) (m : N.Obj),
      ((brDecode X ⋙ L ⋙ codePush S).obj a).1 ⊙ₗ m ≅
        m ⊙ᵣ ((brDecode X ⋙ R ⋙ codePush T).obj a).1}
    (he : IsCenteredCrossing k N.Obj (brDecode X ⋙ L ⋙ codePush S) (brDecode X ⋙ R ⋙ codePush T) e)
    (a : BrCode X) :
    CarriesCrossing (TensorCatBimodule.encodeOfCode S T N).obj (fun m ↦ (e a m).hom)
      fun n ↦ (codedCrossing (TensorCatBimodule.ofCode S T N)
        ((TensorCat.encodeDecodeIso S).app (L.obj ((brDecode X).obj a)).1)
        ((TensorCat.encodeDecodeIso T).app (R.obj ((brDecode X).obj a)).1)
        (uncodedCrossing (encodePushIso L) (encodePushIso R) e ((brDecode X).obj a)) n).hom := by
  refine CarriesCrossing.comp (F := TensorCatBimodule.toOfCode S T N) ?_
    (carriesCrossing_encode _ _ fun g ↦ he.uncodedPush.naturality_right _ g)
  intro (m : N.Obj)
  let x₀ := (L.obj ((brDecode X).obj a)).1
  let y₀ := (R.obj ((brDecode X).obj a)).1
  have hS : ∀ (U : Canon.TensorCat.{u, u, u + 1} k) (x : U.carrier),
      (TensorCat.decodeEncodeIso U).hom.app ((TensorCat.encode U).obj x) =
        (TensorCat.encode U).map ((TensorCat.encodeDecodeIso U).hom.app x) := fun U x ↦
    (TensorCat.codeEquivalence U).unitInv_app_inverse x
  have hb : ∀ {U : Canon.TensorCat.{u, u, u + 1} k} (H : X.carrier ⥤ Center U.carrier),
      (H ⋙ codePush U).map ((brDecode X).map
        ((TensorCat.decodeEncodeIso (tens X.toTensCat)).hom.app a)) =
        (encodePushIso H).hom.app ((brDecode X).obj a) := by
    intro U H
    refine congrArg (H ⋙ codePush U).map ?_
    exact ((TensorCat.codeEquivalence (tens X.toTensCat)).counit_app_functor a).symm
  have hn := he.naturality_left ((TensorCat.decodeEncodeIso (tens X.toTensCat)).hom.app a) m
  rw [show (brDecode X ⋙ L ⋙ codePush S).map _ = _ from hb L,
    show (brDecode X ⋙ R ⋙ codePush T).map _ = _ from hb R] at hn
  let p : (TensorCat.encode S).obj (L.obj ((brDecode X).obj ((brEncode X).obj
      ((brDecode X).obj a)))).1 ⟶ (TensorCat.encode S).obj x₀ :=
    ((encodePushIso L).hom.app ((brDecode X).obj a)).f
  let q : (TensorCat.encode T).obj (R.obj ((brDecode X).obj ((brEncode X).obj
      ((brDecode X).obj a)))).1 ⟶ (TensorCat.encode T).obj y₀ :=
    ((encodePushIso R).hom.app ((brDecode X).obj a)).f
  let p' : (TensorCat.encode S).obj x₀ ⟶ (TensorCat.encode S).obj (L.obj ((brDecode X).obj
      ((brEncode X).obj ((brDecode X).obj a)))).1 :=
    ((encodePushIso L).inv.app ((brDecode X).obj a)).f
  have hp : p' ≫ p = 𝟙 _ :=
    congrArg Center.Hom.f ((encodePushIso L).inv_hom_id_app ((brDecode X).obj a))
  change p ⊵ₗ m ≫ (e a m).hom = (e _ m).hom ≫ m ⊴ᵣ q at hn
  change (𝟙 _ ≫ (TensorCat.decodeEncodeIso S).hom.app ((TensorCat.encode S).obj x₀) ⊵ₗ m) ≫
      (e a m).hom =
    ((TensorCat.encode S).map ((TensorCat.encodeDecodeIso S).hom.app x₀) ⊵ₗ m ≫
        (p' ⊵ₗ m ≫ (e ((brEncode X).obj ((brDecode X).obj a)) m).hom ≫ m ⊴ᵣ q) ≫
          m ⊴ᵣ (TensorCat.encode T).map ((TensorCat.encodeDecodeIso T).inv.app y₀)) ≫
      𝟙 _ ≫ m ⊴ᵣ (TensorCat.decodeEncodeIso T).hom.app ((TensorCat.encode T).obj y₀)
  rw [hS, hS]
  simp only [Category.id_comp, Category.assoc, ← MonoidalRightAction.actionHomRight_comp]
  rw [← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, MonoidalRightAction.actionHomRight_id, Category.comp_id,
    ← hn]
  refine congrArg (_ ≫ ·) ?_
  erw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hp, MonoidalLeftAction.id_actionHomLeft,
    Category.id_comp]

end Coded

section Ends

variable {P R : PrCode k} [MonoidalCategory P.Obj] [MonoidalCategory R.Obj]
  {M N : PrCode k} [MonoidalLeftAction P.Obj M.Obj] [MonoidalRightAction R.Obj M.Obj]
  [BimoduleCategory k P.Obj R.Obj M.Obj]
  [MonoidalLeftAction P.Obj N.Obj] [MonoidalRightAction R.Obj N.Obj]
  [BimoduleCategory k P.Obj R.Obj N.Obj]

/-- A bimodule functor that carries the crossing moved along comparisons of its two ends carries
the crossing with these comparisons. -/
theorem carriesEdge_of_carriesCrossing (F : BimHom k P.Obj R.Obj M.Obj N.Obj) {x x' : P.Obj}
    {y y' : R.Obj} (i : x' ⟶ x) (j : y' ⟶ y) {d : ∀ m : M.Obj, x ⊙ₗ m ⟶ m ⊙ᵣ y}
    {e : ∀ m : M.Obj, x' ⊙ₗ m ⟶ m ⊙ᵣ y'} {e' : ∀ n : N.Obj, x' ⊙ₗ n ⟶ n ⊙ᵣ y'}
    (hF : CarriesCrossing F.obj e e') (h : ∀ m, i ⊵ₗ m ≫ d m = e m ≫ m ⊴ᵣ j) (m : M.Obj) :
    i ⊵ₗ F.obj.toFunctor.obj m ≫ Functor.LaxLeftLinear.μₗ F.obj.toFunctor x m ≫
        F.obj.toFunctor.map (d m) =
      e' (F.obj.toFunctor.obj m) ≫ F.obj.toFunctor.obj m ⊴ᵣ j ≫
        Functor.LaxRightLinear.μᵣ F.obj.toFunctor m y := by
  rw [reassoc_of% (Functor.LaxLeftLinear.μₗ_naturality_left F.obj.toFunctor i m),
    ← Functor.map_comp, h, Functor.map_comp, reassoc_of% (hF m),
    ← Functor.LaxRightLinear.μᵣ_naturality_right]

end Ends

variable {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

/-- A centred collage on `[1]` with comparisons, identities on the collages, of its two ends with
the centred collages of two central algebras is equivalent, by a morphism restricting to these
comparisons, to that of a centered bimodule category. -/
theorem exists_centeredCollage_equivalence (N : CentredCollage k (Fin 2) (BrCode A) (BrCode B))
    (h₀ : (N.restrict sourcePoint).collage = (centralCollage C).collage)
    (h₁ : (N.restrict targetPoint).collage = (centralCollage D).collage)
    (c₀ : CentredCollage.Hom (N.restrict sourcePoint) (centralCollage C))
    (c₁ : CentredCollage.Hom (N.restrict targetPoint) (centralCollage D))
    (hc₀ : HEq c₀.hom (CollageHom.id (centralCollage C).collage))
    (hc₁ : HEq c₁.hom (CollageHom.id (centralCollage D).collage)) :
    ∃ (M : PrTensor.CenteredBimod C D) (H : CentredCollage.Hom N (centeredCollage M)),
      (∀ i j h, (H.hom.app i j h).IsEquivalence) ∧
        HEq (H.restrict sourcePoint) c₀ ∧ HEq (H.restrict targetPoint) c₁ := by
  obtain ⟨E, SA, SB, hc⟩ := N
  obtain ⟨N, _, _, _, _, rfl⟩ := Collage.exists_eq_edge
    (A := TensorCat.code (tens C.toTensCat)) (B := TensorCat.code (tens D.toTensCat)) E h₀ h₁
  obtain ⟨f₀, l₀, r₀⟩ := c₀
  obtain ⟨f₁, l₁, r₁⟩ := c₁
  obtain rfl := eq_of_heq hc₀
  obtain rfl := eq_of_heq hc₁
  obtain ⟨eA, heA, hA'⟩ := exists_centeredCrossing_of_ends (G₀ := codedLeftCenter C)
    (G₁ := codedLeftCenter D) (hG₀ := isCocontinuousLinear_codedLeft C)
    (hG₁ := isCocontinuousLinear_codedLeft D) (hbr₀ := fun _ _ ↦ Functor.LaxBraided.braided _ _)
    (hbr₁ := fun _ _ ↦ Functor.LaxBraided.braided _ _) SA l₀ l₁
  obtain ⟨eB, heB, hB'⟩ := exists_centeredCrossing_of_ends (G₀ := codedRightCenter C)
    (G₁ := codedRightCenter D) (hG₀ := isCocontinuousLinear_codedRight C)
    (hG₁ := isCocontinuousLinear_codedRight D) (hbr₀ := codedRight_braided C)
    (hbr₁ := codedRight_braided D) SB r₀ r₁
  let T₀ : Canon.TensorCatBimodule (alg C).toTensorCat (alg D).toTensorCat :=
    TensorCatBimodule.ofCode (tens C.toTensCat) (tens D.toTensCat) N
  have uA := IsCenteredCrossing.uncodedPush (X := A) (S := tens C.toTensCat)
    (T := tens D.toTensCat) (L := C.left) (R := D.left) heA
  have uB := IsCenteredCrossing.uncodedPush (X := B) (S := tens C.toTensCat)
    (T := tens D.toTensCat) (L := C.right) (R := D.right) heB
  let _ : MonoidalLeftAction (alg C).carrier T₀.carrier := T₀.leftAction
  let _ : MonoidalRightAction (alg D).carrier T₀.carrier := T₀.rightAction
  let _ : BimoduleCategory k (alg C).carrier (alg D).carrier T₀.carrier := T₀.bimodule
  let U : Canon.CenteredBimodule (alg C) (alg D) :=
    { toTensorCatBimodule := T₀
      centeredLeft :=
        { iso := fun a m ↦ uncodedCrossing (encodePushIso (X := A) (S := tens C.toTensCat) C.left)
            (encodePushIso (X := A) (S := tens D.toTensCat) D.left) eA a m
          naturality_left := uA.naturality_left
          naturality_right := uA.naturality_right
          iso_left_action := uA.crossesLeft
          iso_right_action := uA.crossesRight
          iso_tensor := uA.tensor_hom }
      centeredRight :=
        { iso := fun b m ↦ uncodedCrossing (encodePushIso (X := B) (S := tens C.toTensCat) C.right)
            (encodePushIso (X := B) (S := tens D.toTensCat) D.right) eB b m
          naturality_left := uB.naturality_left
          naturality_right := uB.naturality_right
          iso_left_action := uB.crossesLeft
          iso_right_action := uB.crossesRight
          iso_tensor := uB.tensor_hom } }
  let M := centeredBack U
  have hA : ∀ a, M.centering ((brDecode A).obj a, 𝟙_ B.bop.carrier) =
      fun m ↦ U.centeredLeft.iso ((brDecode A).obj a) m :=
    fun a ↦ pairCentering_left (bimodBack T₀) U.centeredLeft U.centeredRight _
  have hB : ∀ b, M.centering (𝟙_ A.carrier, (brDecode B).obj b) =
      fun m ↦ U.centeredRight.iso ((brDecode B).obj b) m :=
    fun b ↦ pairCentering_right (bimodBack T₀) U.centeredLeft U.centeredRight _
  have cA : ∀ a, CarriesCrossing (TensorCatBimodule.encodeOfCode _ _ N).obj
      (fun m ↦ (eA a m).hom)
      fun n ↦ (centeredCrossing M ((brDecode A).obj a, 𝟙_ B.bop.carrier) n).hom := by
    intro a
    have h := carriesCrossing_encodeOfCode (X := A) (S := tens C.toTensCat)
      (T := tens D.toTensCat) (L := C.left) (R := D.left) heA a
    unfold centeredCrossing
    rw [hA a]
    exact h
  have cB : ∀ b, CarriesCrossing (TensorCatBimodule.encodeOfCode _ _ N).obj
      (fun m ↦ (eB b m).hom)
      fun n ↦ (centeredCrossing M (𝟙_ A.carrier, (brDecode B).obj b) n).hom := by
    intro b
    have h := carriesCrossing_encodeOfCode (X := B) (S := tens C.toTensCat)
      (T := tens D.toTensCat) (L := C.right) (R := D.right) heB b
    unfold centeredCrossing
    rw [hB b]
    exact h
  let E : EdgeEnds SA SB (centeredLeftSystem M) (centeredRightSystem M) :=
    { leftSource := l₀, leftTarget := l₁, rightSource := r₀, rightTarget := r₁ }
  have hF : E.Carries (TensorCatBimodule.encodeOfCode _ _ N) :=
    ⟨fun a X ↦ carriesEdge_of_carriesCrossing _ _ _ (cA a) (hA' a) X,
      fun b X ↦ carriesEdge_of_carriesCrossing _ _ _ (cB b) (hB' b) X⟩
  refine ⟨M, E.edgeHom hc (centeredCollage M).centralize hF, ?_,
    heq_of_eq (E.edgeHom_source hc (centeredCollage M).centralize hF),
    heq_of_eq (E.edgeHom_target hc (centeredCollage M).centralize hF)⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  exacts [(inferInstance : (𝟭 (TensorCat.code (tens C.toTensCat)).Obj).IsEquivalence),
    (inferInstance : (TensorCatBimodule.encodeOfCode (tens C.toTensCat) (tens D.toTensCat)
      N).obj.toFunctor.IsEquivalence),
    (inferInstance : (𝟭 (TensorCat.code (tens D.toTensCat)).Obj).IsEquivalence)]

end BraidedDualizability.BrTensModel

end
