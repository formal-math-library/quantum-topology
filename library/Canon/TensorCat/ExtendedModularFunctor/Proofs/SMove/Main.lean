/-
The S-move of a field theory.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Field
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueLinear
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Readers
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Shift
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Torus.Quarter
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Twist.Seam
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Weight
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.SphereIso

/-!
# The S-move of a field theory

In the theory of the invariant the summands of a glued torus are multiplied by the twists under
the twist along the seam, the weight one gives `D / τ⁻` and the quarter turn exchanges the twist
along the seam with that along the segment.  With the pairing of the two solid tori this gives the
field `sMove`.

## Main results

* `BordismPresentation.ModularFunctor.bijective_torusSummand`.
* `BordismPresentation.ModularFunctor.HasInvariantValue.sMove_of_value`.
-/

open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR TensorCat
open scoped DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ}
  {D : ℂ} {Th : GraphTheory C}

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- The summands form a decomposition when the gluing maps do. -/
theorem bijective_torusSummand {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (P : StandardSphere S 3)
    (sphereIso : ∀ l : S.index → TensorCat.SimpleClass C,
      Th.space S l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (l (P.order k)).out)))
    (σ : TensorCat.SimpleClass C → TensorCat.SimpleClass C)
    (d : ∀ p : TensorCat.SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
    (l : T.index → TensorCat.SimpleClass C) (V : C)
    (ht : ∀ q, [V, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out)
    (hglue : open Classical in Function.Bijective (DirectSum.toModule ℂ
      (TensorCat.SimpleClass C) (Th.space T l) fun p =>
        Th.glueMap G l p (σ p) ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ))) :
    open Classical in Function.Bijective (DirectSum.toModule ℂ (TensorCat.SimpleClass C)
      (Th.space T l) (torusSummand G (Th.glueMap G) P sphereIso σ d l V ht)) := by
  classical
  let e : ∀ q : TensorCat.SimpleClass C, tensorWord [V, q.out, (q.out)ᘁ] ≅
      tensorWord (List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out) := fun q =>
    whiskerLeftIso V (whiskerLeftIso q.out (whiskerRightIso (d q) (𝟙_ C))) ≪≫
      eqToIso (congrArg tensorWord (ht q))
  let W : ∀ q : TensorCat.SimpleClass C,
      (𝟙_ C ⟶ tensorWord [V, q.out, (q.out)ᘁ]) →ₗ[ℂ] Th.space S (glueLab G q (σ q) l) := fun q =>
    (sphereIso _).symm.toLinearMap ∘ₗ Linear.rightComp ℂ (𝟙_ C) (e q).hom
  have hWb : ∀ q, Function.Bijective (W q) := fun q =>
    (sphereIso _).symm.bijective.comp (Iso.homToEquiv (e q)).bijective
  have hW : DirectSum.toModule ℂ (TensorCat.SimpleClass C) (Th.space T l)
      (torusSummand G (Th.glueMap G) P sphereIso σ d l V ht) =
      DirectSum.toModule ℂ (TensorCat.SimpleClass C) (Th.space T l)
        (fun p => Th.glueMap G l p (σ p) ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ)) ∘ₗ
        DirectSum.lmap W := by
    refine DirectSum.linearMap_ext ℂ fun q => LinearMap.ext fun u => ?_
    simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.toModule_lof]
    rfl
  rw [hW]
  exact hglue.comp ⟨(DirectSum.lmap_injective _).2 fun q => (hWb q).1,
    (DirectSum.lmap_surjective _).2 fun q => (hWb q).2⟩

omit [BraidedCategory C] [Linear ℂ C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- A pairing through an identification with the dual is not zero. -/
theorem evaluation_comp_ne_zero (p : TensorCat.SimpleClass C) {q : C} (e : (p.out)ᘁ ≅ q) :
    e.inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ ≠ 0 := fun h => by
  have h0 : ε_ p.out (p.out)ᘁ = 0 := by
    rw [← (cancel_epi (e.inv ▷ p.out)), h, Limits.comp_zero]
  have hz := ExactPairing.evaluation_coevaluation (X := p.out) (Y := (p.out)ᘁ)
  rw [h0, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.comp_zero] at hz
  have h2 := congrArg (fun f => (λ_ p.out).inv ≫ f ≫ (ρ_ p.out).hom) hz
  exact SimpleClass.id_out_ne_zero p (by simpa using h2.symm)

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- A map that is bijective after a gluing is bijective after the summand. -/
theorem bijective_comp_torusSummand {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (P : StandardSphere S 3)
    (sphereIso : ∀ l : S.index → TensorCat.SimpleClass C,
      Th.space S l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (l (P.order k)).out)))
    (σ : TensorCat.SimpleClass C → TensorCat.SimpleClass C)
    (d : ∀ p : TensorCat.SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
    (l : T.index → TensorCat.SimpleClass C) (V : C)
    (ht : ∀ q, [V, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out) (q : TensorCat.SimpleClass C)
    {M : Type} [AddCommGroup M] [Module ℂ M] {K : Th.space T l →ₗ[ℂ] M}
    (hK : Function.Bijective
      (K ∘ₗ Th.glueMap G l q (σ q) ((d q).inv ▷ q.out ≫ ε_ q.out (q.out)ᘁ))) :
    Function.Bijective fun u => K (torusSummand G (Th.glueMap G) P sphereIso σ d l V ht q u) := by
  let e : tensorWord [V, q.out, (q.out)ᘁ] ≅
      tensorWord (List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out) :=
    whiskerLeftIso V (whiskerLeftIso q.out (whiskerRightIso (d q) (𝟙_ C))) ≪≫
      eqToIso (congrArg tensorWord (ht q))
  exact hK.comp ((sphereIso _).symm.bijective.comp (Iso.homToEquiv e).bijective)

/-- **The S-move of the theory**, from the value of the two linked solid tori. -/
theorem HasInvariantValue.sMove_of_value (h : IsModular ℂ θ)
    (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) {S T : ParametrizedSurface} (P : StandardSphere S 3)
    (G : Gluing S (P.order 1) (P.order 2) T)
    (ta tb : T.surface.carrier ≃ₜ T.surface.carrier)
    (hta : T.IsTwistAlong (seamCurve P G) ta) (htb : T.IsTwistAlong (segmentCurve P G) tb)
    (f : Morphism T T) (hf : f.IsRepresentedBy ((ta.trans tb).trans ta)) (hfw : f.weight = 0)
    (σ : TensorCat.SimpleClass C → TensorCat.SimpleClass C)
    (d : ∀ p : TensorCat.SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
    (l : T.index → TensorCat.SimpleClass C) (V p : TensorCat.SimpleClass C)
    (hs : [V.out, p.out, (σ p).out] = List.ofFn fun k =>
      (glueLab G p (σ p) (fun c => l (f.perm c)) (P.order k)).out)
    (ht : ∀ q, [V.out, q.out, (σ q).out] =
      List.ofFn fun k => (glueLab G q (σ q) l (P.order k)).out)
    (hV : ∀ (ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2) (X : Morphism T T)
      [Subsingleton T.index], IsTorusChart P G ι → IsQuarter ι X → ∀ p q
      (u : 𝟙_ C ⟶ tensorWord [V.out, p.out, (p.out)ᘁ])
      (φ : tensorWord (List.ofFn fun k => outColours (glueLab G q (σ q) l) (P.order k)) ⟶ 𝟙_ C)
      (Y Y' : SmoothModel T)
      (W : DecoratedCobordism ((wordModel P).decorate (outColours (glueLab G p (σ p) l)))
        (Y.decorate fun j => (l (X.perm j)).out))
      (hW : IsHandle (swapGluing G) (wordModel P) Y (RibbonDiagramB.coupon (.of ((σ p).out, true))
        (.of (p.out, false)) (mate ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ))) W)
      (W' : DecoratedCobordism (Y'.decorate fun j => (l j).out)
        ((wordModel P).decorate (outColours (glueLab G q (σ q) l))))
      (hW' : IsCohandle (swapGluing G) (wordModel P) Y'
        (RibbonDiagramB.coupon (.of (q.out, false)) (.of ((σ q).out, true)) (d q).hom) W'),
      Th.value (wordFill M (allProjective h) P (outColours (glueLab G p (σ p) l)) three_ne_zero
          (u ≫ V.out ◁ p.out ◁ ((d p).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht p))) ≫
        Cob.homMk (S := (⟨(wordModel P).decorate (outColours (glueLab G p (σ p) l))⟩ :
            Cob (cobordismLaws C))) (T := ⟨Y.decorate fun j => (l (X.perm j)).out⟩) W
          hW.isAdmissible ≫
        cylinderMor Y Y' X (fun j => (l j).out) ≫
        Cob.homMk (S := (⟨Y'.decorate fun j => (l j).out⟩ : Cob (cobordismLaws C)))
          (T := ⟨(wordModel P).decorate (outColours (glueLab G q (σ q) l))⟩) W' hW'.isAdmissible ≫
        wordCap M P (outColours (glueLab G q (σ q) l)) φ) =
      D⁻¹ * I.modTrace ⟨_, allProjective h _⟩ (φ ≫ u ≫ loopWord θ V.out p.out q.out ≫
        V.out ◁ q.out ◁ ((d q).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht q))))
    (u : 𝟙_ C ⟶ tensorWord [V.out, p.out, (σ p).out]) :
    Th.spaceMap f l (Th.glueMap G _ p (σ p) ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ)
        ((hT.sphereEquiv h hD M hθ P _).symm (u ≫ eqToHom (congrArg tensorWord hs)))) =
      ∑ q : TensorCat.SimpleClass C,
        Th.glueMap G l q (σ q) ((d q).inv ▷ q.out ≫ ε_ q.out (q.out)ᘁ)
          ((hT.sphereEquiv h hD M hθ P _).symm ((ribbonScalarDim ℂ θ q.out / D) •
            (u ≫ V.out ◁ p.out ◁ ((d p).inv ▷ 𝟙_ C) ≫ loopWord θ V.out p.out q.out ≫
              V.out ◁ q.out ◁ ((d q).hom ▷ 𝟙_ C) ≫ eqToHom (congrArg tensorWord (ht q))))) := by
  obtain ⟨ι, hι⟩ := exists_isTorusChart P G
  obtain ⟨X, k, hX, -⟩ := exists_quarter hι
  obtain ⟨j₀, -, hj₀⟩ := exists_keep_eq P G
  have : Subsingleton T.index := ⟨fun i i' => (hj₀ i).trans (hj₀ i').symm⟩
  let A : Morphism T T := ⟨Equiv.refl _, Quot.mk _ ⟨ta, isDiscHomeo_of_isTwistAlong hta⟩, 0⟩
  let B : Morphism T T := ⟨Equiv.refl _, Quot.mk _ ⟨tb, isDiscHomeo_of_isTwistAlong htb⟩, 0⟩
  have hA : A.IsRepresentedBy ta := ⟨isDiscHomeo_of_isTwistAlong hta, rfl⟩
  have hB : B.IsRepresentedBy tb := ⟨isDiscHomeo_of_isTwistAlong htb, rfl⟩
  have hB₁ : ({ B with weight := B.weight + 1 } : Morphism T T).IsRepresentedBy tb :=
    ⟨isDiscHomeo_of_isTwistAlong htb, rfl⟩
  have hD0 : D ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hD
    exact h.premodularDim_ne_zero ℂ hD.symm
  have hg : gaussSum ℂ θ (-1) ≠ 0 := fun h0 => by
    have h1 := h.gaussSum_mul_gaussSum ℂ
    rw [h0, mul_zero] at h1
    exact h.premodularDim_ne_zero ℂ h1.symm
  have hd : ∀ q : TensorCat.SimpleClass C, (d q).hom ≠ 0 := fun q h0 => by
    refine SimpleClass.id_out_ne_zero (σ q) ?_
    rw [← (d q).inv_hom_id, h0, Limits.comp_zero]
  have hc : ∀ q : TensorCat.SimpleClass C, (d q).inv ▷ q.out ≫ ε_ q.out (q.out)ᘁ ≠ 0 :=
    fun q => evaluation_comp_ne_zero q (d q)
  refine hT.sMove_of_pairing h hD M hθ G (Th.glueMap G) P (hT.sphereEquiv h hD M hθ P)
    (fun l u => sphereVec_apply M hθ (allProjective h) P (outColours l) (by norm_num) u)
    σ d l V.out ht
    (bijective_torusSummand G P (hT.sphereEquiv h hD M hθ P) σ d l V.out ht
      (hT.bijective_toModule_glueMap h hD M G l σ _ hc)) f A B
    { B with weight := B.weight + 1 } X
    (twistWord_eq_comp hι hta htb hA hB rfl rfl hf hfw)
    (quarter_comp_twist hι hta htb hA hB₁ rfl rfl hX)
    (halfTurn_comp_twist hι hta hA rfl hX)
    (fun x => hT.endMap_addWeight (div_ne_zero hD0 hg) B l x) ?_
    (fun q => Th.coglueMap G l q (σ q) (d q).hom)
    (fun q j hqj u => hT.coglueMap_glueMap_eq_zero h hD M G l hqj _ _ _)
    (fun q => bijective_comp_torusSummand G P (hT.sphereEquiv h hD M hθ P) σ d l V.out ht q
      (hT.bijective_coglueMap_glueMap h hD M G l (hc q) (hd q))) ?_ p hs u
  rotate_left
  · intro p q u φ
    obtain ⟨Y, W, hW⟩ := exists_handle (swapGluing G) (wordModel P)
      (lS := outColours (glueLab G p (σ p) l)) (l := fun j => (l (X.perm j)).out)
      (congrArg SimpleClass.out (Labels.glueLab_snd G p (σ p) l))
      (congrArg SimpleClass.out (Labels.glueLab_fst G p (σ p) l))
      (fun j => congrArg SimpleClass.out ((Labels.glueLab_keep G p (σ p) l j).trans
        (congrArg l (Subsingleton.elim _ _)))) (mate ((d p).inv ▷ p.out ≫ ε_ p.out (p.out)ᘁ))
    obtain ⟨Y', W', hW'⟩ := exists_cohandle (swapGluing G) (wordModel P)
      (lS := outColours (glueLab G q (σ q) l)) (l := fun j => (l j).out)
      (congrArg SimpleClass.out (Labels.glueLab_snd G q (σ q) l))
      (congrArg SimpleClass.out (Labels.glueLab_fst G q (σ q) l))
      (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G q (σ q) l j)) (d q).hom
    exact (hT.closeFun_coglueMap_torusSummand h hD M hθ P G X σ d l V.out ht p q u φ hW hW').trans
      (hV ι X hι hX p q u φ Y Y' W hW W' hW')
  intro j u
  obtain ⟨fs, g, kf, kg, hfs, hg', hturn, hfsw, hgw, hfsp, hgp, hbody, hgta⟩ :=
    exists_turn_seam P G hta
  have e : g = A := morphism_eq hgw hgta hA hgp
  rw [← e]
  exact endMap_torusSummand_of_turn Th.spaceMap G (Th.glueMap G) P
    (hT.sphereEquiv h hD M hθ P) θ fs g
    (fun i => by rw [hfsp]; rfl)
    (fun l p q c hl x => Th.glueMap_natural G G hfs hg' hbody (by rw [hfsp]; rfl)
      (by rw [hfsp]; rfl) (fun i => by rw [hfsp, hgp]; rfl) (hgw.trans hfsw.symm) l p q c hl x)
    (fun A V B hA l hs ht x => hT.sphereEquiv_twist h hD M hθ P A V B fs hfs hfsw
      (by rw [hA]; exact hturn) l hs ht x)
    σ d l V.out ht j u

end BordismPresentation.ModularFunctor

end
