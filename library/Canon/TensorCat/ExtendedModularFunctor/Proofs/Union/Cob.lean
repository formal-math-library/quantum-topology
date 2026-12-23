/-
Disjoint unions and empty surfaces in the category of decorated cobordisms.
-/
import Canon.DGGPR.Proofs.Spanning.Reduction
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Change
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Union

/-!
# Disjoint unions of extended surfaces as cobordisms

Between any models the cobordism of a morphism is invertible, a disjoint union is the tensor
product and a surface without points is the unit, compatibly with morphisms, associativity,
symmetry and the unit.

## Main definitions

* `BordismPresentation.ModularFunctor.unionCob`, `BordismPresentation.ModularFunctor.emptyCob`.

## Main results

* `BordismPresentation.ModularFunctor.isIso_cylinderMor`.
* `BordismPresentation.ModularFunctor.cylinderMor_unionCob`, `unionCob_assoc`, `unionCob_comm`,
  `unionCob_empty`, `cylinderMor_emptyCob`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Filter AlgebraicTopology BordismB BordismB.ParametrizedSurface
  CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S T U : ParametrizedSurface}

/-- A diffeomorphism equal to a homeomorphism read in the models represents it. -/
theorem SmoothModel.represents_of_eq {X : SmoothModel S} {Y : SmoothModel T}
    {σ : S.index ≃ T.index} {h : DiscHomeo σ}
    {d : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier}
    (e : ∀ z, d (X.homeo z) = Y.homeo (h.1 z)) : X.Represents Y h d :=
  ⟨⟨fun p => d p.2, d.continuous.comp continuous_snd⟩, fun _ => d.bijective,
    fun x => (congrArg d (X.homeo.apply_symm_apply x).symm).trans (e _), fun _ => rfl,
    fun _ => Eventually.of_forall fun _ _ => rfl⟩

/-- Every morphism of extended surfaces has a left inverse. -/
theorem exists_morphism_comp_eq_id (f : Morphism S T) :
    ∃ g : Morphism T S, g.comp f = Morphism.id S := by
  obtain ⟨⟨h, hh⟩, hc⟩ := Quot.exists_rep f.isotopyClass
  have hk : IsDiscHomeo f.perm.symm h.symm :=
    ⟨hh.1.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint,
      fun i z hz => by
        rw [h.symm_apply_eq, hh.2 _ z hz, Equiv.apply_symm_apply]⟩
  let μ := S.form.maslovIndexB
    ((⟨f.perm.symm, Quot.mk _ ⟨h.symm, hk⟩, 0⟩ : Morphism T S).push (f.push S.lagrangian))
    ((⟨f.perm.symm, Quot.mk _ ⟨h.symm, hk⟩, 0⟩ : Morphism T S).push T.lagrangian) S.lagrangian
  refine ⟨⟨f.perm.symm, Quot.mk _ ⟨h.symm, hk⟩, μ - f.weight⟩,
    morphism_eq (h := Homeomorph.refl _) ?_ ⟨?_, ?_⟩ ⟨isDiscHomeo_refl, rfl⟩
      f.perm.self_trans_symm⟩
  · show μ - f.weight + f.weight - μ = 0
    simp
  · exact ⟨Manifold.Orientation.homeomorphPreserves_id _, fun i z _ =>
      congrArg (fun j => S.disc j z) (f.perm.symm_apply_apply i).symm⟩
  · show _ = Morphism.compClass _ f
    rw [Morphism.compClass, ← hc]
    exact congrArg (Quot.mk _) (Subtype.ext (Homeomorph.ext fun x => (h.symm_apply_apply x).symm))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S' T' U' : ParametrizedSurface}

/-- The cobordism of a morphism followed by one of equal colours. -/
theorem cylinderMor_congr (X : SmoothModel S) (Y : SmoothModel T) {f f' : Morphism S T}
    (hf : f = f') {l l' : T.index → C} (h : l = l') :
    cylinderMor X Y f l ≫ eqToHom (by rw [h]) =
      eqToHom (by rw [hf, h]) ≫ cylinderMor X Y f' l' := by
  subst hf h
  simp

/-- The cobordism of every morphism is a split monomorphism. -/
theorem exists_cylinderMor_comp_eq_id (X : SmoothModel S) (Y : SmoothModel T) (f : Morphism S T)
    (l : T.index → C) :
    ∃ (g : Morphism T S) (h : (fun i => l (f.perm (g.perm i))) = l),
      cylinderMor X Y f l ≫ eqToHom (by rw [h]) ≫
        cylinderMor Y X g (fun i => l (f.perm i)) = 𝟙 _ := by
  obtain ⟨g, hg⟩ := exists_morphism_comp_eq_id f
  have hp : ∀ i, g.perm (f.perm i) = i := fun i =>
    congrArg (fun e : Morphism S S => e.perm i) hg
  have h : (fun i => l (f.perm (g.perm i))) = l := funext fun i => by
    obtain ⟨j, rfl⟩ := f.perm.surjective i
    rw [hp]
  refine ⟨g, h, ?_⟩
  rw [← Category.assoc, cylinderMor_congr X Y rfl h.symm, Category.assoc]
  refine (congrArg (CategoryStruct.comp (eqToHom _))
    (cylinderMor_comp g f fun i => l (f.perm i)).symm).trans ?_
  have h1 := cylinderMor_congr X X hg (rfl : (fun i => l (f.perm i)) = _)
  rw [eqToHom_refl, Category.comp_id] at h1
  refine (congrArg (CategoryStruct.comp _)
    (h1.trans (whisker_eq _ (cylinderMor_id X _)))).trans ?_
  exact (whisker_eq _ (Category.comp_id _)).trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

/-- **The cobordism of every morphism is invertible.** -/
theorem isIso_cylinderMor (X : SmoothModel S) (Y : SmoothModel T) (f : Morphism S T)
    (l : T.index → C) : IsIso (cylinderMor X Y f l) := by
  obtain ⟨g, h, hA⟩ := exists_cylinderMor_comp_eq_id X Y f l
  obtain ⟨f', h', hB⟩ := exists_cylinderMor_comp_eq_id Y X g fun i => l (f.perm i)
  have : IsSplitMono (cylinderMor Y X g fun i => l (f.perm i)) := ⟨⟨⟨_, hB⟩⟩⟩
  set B := eqToHom (by rw [h]) ≫ cylinderMor Y X g (fun i => l (f.perm i)) with hBdef
  have : Mono B := mono_comp _ _
  have : IsSplitEpi B := ⟨⟨⟨cylinderMor X Y f l, hA⟩⟩⟩
  have : IsIso B := isIso_of_mono_of_isSplitEpi B
  rw [show cylinderMor X Y f l = inv B by rw [← cancel_mono B, IsIso.inv_hom_id]; exact hA]
  infer_instance

/-- The identity represents the identity morphism. -/
theorem isRepresentedBy_id (S : ParametrizedSurface) :
    (Morphism.id S).IsRepresentedBy (Homeomorph.refl S.surface.carrier) :=
  ⟨isDiscHomeo_refl, rfl⟩

/-- **A disjoint union as a tensor product**: between any models. -/
def unionCob (P : Union S T U) (X : SmoothModel S) (Y : SmoothModel T) (Z : SmoothModel U)
    {n : U.index → C} {l : S.index → C} {m : T.index → C} (hn : n = unionLab P l m) :
    (⟨Z.decorate n⟩ : Cob (cobordismLaws C)) ≅ ⟨X.decorate l⟩ ⊗ ⟨Y.decorate m⟩ :=
  modelIso Z (unionModel P X Y) n ≪≫
    Cob.isoMk (S := ⟨(unionModel P X Y).decorate n⟩) (T := ⟨(X.decorate l).sum (Y.decorate m)⟩)
      (unionModelIso P X Y hn)

/-- It takes the cobordism of a disjoint union of morphisms to the tensor product. -/
theorem cylinderMor_unionCob (P : Union S T U) (P' : Union S' T' U') (X : SmoothModel S)
    (Y : SmoothModel T) (Z : SmoothModel U) (X' : SmoothModel S') (Y' : SmoothModel T')
    (Z' : SmoothModel U') (f : Morphism S S') (g : Morphism T T') (k : Morphism U U')
    {hf : S.surface.carrier ≃ₜ S'.surface.carrier} {hg : T.surface.carrier ≃ₜ T'.surface.carrier}
    {hk : U.surface.carrier ≃ₜ U'.surface.carrier} (hfr : f.IsRepresentedBy hf)
    (hgr : g.IsRepresentedBy hg) (hkr : k.IsRepresentedBy hk)
    (hcomm : ∀ x, P'.homeo (hk x) = Sum.map hf hg (P.homeo x))
    (hw : k.weight = f.weight + g.weight) {n' : U'.index → C} {l : S'.index → C}
    {m : T'.index → C} (hn' : n' = unionLab P' l m)
    (hn : (fun i => n' (k.perm i)) =
      unionLab P (fun i => l (f.perm i)) fun i => m (g.perm i)) :
    cylinderMor Z Z' k n' ≫ (unionCob P' X' Y' Z' hn').hom =
      (unionCob P X Y Z hn).hom ≫ (cylinderMor X X' f l ⊗ₘ cylinderMor Y Y' g m) := by
  subst hn'
  show cylinderMor Z Z' k _ ≫ cylinderMor Z' (unionModel P' X' Y') (Morphism.id U') _ ≫
      Cob.ofIso (L := cobordismLaws C) (S := ⟨(unionModel P' X' Y').decorate (unionLab P' l m)⟩)
        (T := ⟨(X'.decorate l).sum (Y'.decorate m)⟩) (unionModelIso P' X' Y' rfl) =
    (cylinderMor Z (unionModel P X Y) (Morphism.id U) (fun i => unionLab P' l m (k.perm i)) ≫
      Cob.ofIso (L := cobordismLaws C)
        (S := ⟨(unionModel P X Y).decorate fun i => unionLab P' l m (k.perm i)⟩)
        (T := ⟨(X.decorate fun i => l (f.perm i)).sum (Y.decorate fun i => m (g.perm i))⟩)
        (unionModelIso P X Y hn)) ≫ _
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker ((cylinderMor_comp_id Z Z' _ k _).trans
    (cylinderMor_id_comp Z (unionModel P X Y) _ k _).symm) _).trans ((Category.assoc _ _ _).trans
      ((congrArg (CategoryStruct.comp _) (cylinderMor_union P P' X Y X' Y' f g k hfr hgr hkr hcomm
        hw l m hn.symm)).trans (Category.assoc _ _ _).symm)))

/-- It absorbs changes of models of the parts. -/
theorem unionCob_modelIso (P : Union S T U) (X X' : SmoothModel S) (Y Y' : SmoothModel T)
    (Z : SmoothModel U) {n : U.index → C} {l : S.index → C} {m : T.index → C}
    (hn : n = unionLab P l m) :
    (unionCob P X Y Z hn).hom ≫ ((modelIso X X' l).hom ⊗ₘ (modelIso Y Y' m).hom) =
      (unionCob P X' Y' Z hn).hom := by
  refine (cylinderMor_unionCob P P X Y Z X' Y' Z (Morphism.id S) (Morphism.id T) (Morphism.id U)
    (isRepresentedBy_id S) (isRepresentedBy_id T) (isRepresentedBy_id U) (fun x => ?_) rfl hn
    hn).symm.trans ?_
  · rcases h : P.homeo x with y | y <;> simpa using h
  · exact (eq_whisker (cylinderMor_id Z n) _).trans (Category.id_comp _)

/-- Two isomorphisms out of two models which agree through the homeomorphisms differ by the
change of model. -/
theorem modelIso_comp_ofIso (U₁ U₂ : SmoothModel S) (n : S.index → C) {A : DecoratedSurface C}
    (g₁ : SurfaceIso (U₁.decorate n) A) (g₂ : SurfaceIso (U₂.decorate n) A)
    (hg : ∀ z, g₁.toDiffeomorph (U₁.homeo z) = g₂.toDiffeomorph (U₂.homeo z)) :
    cylinderMor U₁ U₂ (Morphism.id S) n ≫
        Cob.ofIso (L := cobordismLaws C) (S := ⟨U₂.decorate n⟩) (T := ⟨A⟩) g₂ =
      Cob.ofIso (S := ⟨U₁.decorate n⟩) (T := ⟨A⟩) g₁ := by
  rw [cylinderMor_eq_ofIso (X := U₁) (Y := U₂) (Morphism.id S) n (h := ⟨_, isDiscHomeo_refl⟩) rfl
    rfl (g₁.trans g₂.symm) (SmoothModel.represents_of_eq fun z =>
      (congrArg g₂.toDiffeomorph.symm (hg z)).trans (g₂.toDiffeomorph.symm_apply_apply _))]
  refine (Cob.ofIso_comp_ofIso (L := cobordismLaws C) (S := ⟨U₁.decorate n⟩)
    (T := ⟨U₂.decorate n⟩) (U := ⟨A⟩) _ g₂).trans (congrArg _ (SurfaceIso.ext_apply fun x => ?_))
  exact g₂.toDiffeomorph.apply_symm_apply _

section Generic

variable {A B D E F : DecoratedSurface C}

/-- Two isomorphisms onto disjoint unions and the associator compose to an isomorphism. -/
theorem ofIso_whiskerRight_associator (g : SurfaceIso F (E.sum D)) (h : SurfaceIso E (A.sum B)) :
    Cob.ofIso (L := cobordismLaws C) (S := ⟨F⟩) (T := ⟨E.sum D⟩) g ≫
        ((Cob.ofIso (L := cobordismLaws C) (S := ⟨E⟩) (T := ⟨A.sum B⟩) h :
          (⟨E⟩ : Cob (cobordismLaws C)) ⟶ ⟨A⟩ ⊗ ⟨B⟩) ▷ ⟨D⟩) ≫ (α_ _ _ _).hom =
      Cob.ofIso (S := ⟨F⟩) (T := ⟨A.sum (B.sum D)⟩)
        ((g.trans (h.sumCongr (SurfaceIso.refl D))).trans (SurfaceIso.sumAssoc A B D)) := by
  show Cob.ofIso _ ≫ Cob.sumHom (Cob.ofIso _) (𝟙 _) ≫ Cob.ofIso _ = _
  rw [Cob.sumHom_ofIso_id]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (eq_whisker (Cob.ofIso_comp_ofIso _ _) _).trans (Cob.ofIso_comp_ofIso _ _)

/-- Two isomorphisms onto disjoint unions compose to an isomorphism. -/
theorem ofIso_whiskerLeft (g : SurfaceIso F (A.sum E)) (h : SurfaceIso E (B.sum D)) :
    Cob.ofIso (L := cobordismLaws C) (S := ⟨F⟩) (T := ⟨A.sum E⟩) g ≫
        ((⟨A⟩ : Cob (cobordismLaws C)) ◁
          (Cob.ofIso (L := cobordismLaws C) (S := ⟨E⟩) (T := ⟨B.sum D⟩) h :
            (⟨E⟩ : Cob (cobordismLaws C)) ⟶ ⟨B⟩ ⊗ ⟨D⟩)) =
      Cob.ofIso (S := ⟨F⟩) (T := ⟨A.sum (B.sum D)⟩)
        (g.trans ((SurfaceIso.refl A).sumCongr h)) := by
  show Cob.ofIso _ ≫ Cob.sumHom (𝟙 _) (Cob.ofIso _) = _
  rw [Cob.sumHom_id_ofIso]
  exact Cob.ofIso_comp_ofIso _ _

/-- An isomorphism onto a disjoint union with the empty surface and the right unitor compose to
an isomorphism. -/
theorem ofIso_whiskerLeft_rightUnitor (g : SurfaceIso F (A.sum E))
    (h : SurfaceIso E DecoratedSurface.empty) :
    Cob.ofIso (L := cobordismLaws C) (S := ⟨F⟩) (T := ⟨A.sum E⟩) g ≫
        ((⟨A⟩ : Cob (cobordismLaws C)) ◁
          (Cob.ofIso (L := cobordismLaws C) (S := ⟨E⟩) (T := ⟨DecoratedSurface.empty⟩) h :
            (⟨E⟩ : Cob (cobordismLaws C)) ⟶ 𝟙_ _)) ≫ (ρ_ _).hom =
      Cob.ofIso (S := ⟨F⟩) (T := ⟨A⟩)
        ((g.trans ((SurfaceIso.refl A).sumCongr h)).trans (SurfaceIso.sumEmpty A)) := by
  show Cob.ofIso _ ≫ Cob.sumHom (𝟙 _) (Cob.ofIso _) ≫ Cob.ofIso _ = _
  rw [Cob.sumHom_id_ofIso]
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (eq_whisker (Cob.ofIso_comp_ofIso _ _) _).trans (Cob.ofIso_comp_ofIso _ _)

end Generic

/-- It absorbs a change of model of the first part. -/
theorem unionCob_modelIso_left (P : Union S T U) (X X' : SmoothModel S) (Y : SmoothModel T)
    (Z : SmoothModel U) {n : U.index → C} {l : S.index → C} {m : T.index → C}
    (hn : n = unionLab P l m) :
    (unionCob P X Y Z hn).hom ≫
        ((modelIso X X' l).hom ▷ (⟨Y.decorate m⟩ : Cob (cobordismLaws C))) =
      (unionCob P X' Y Z hn).hom :=
  (whisker_eq _ ((tensorHom_id _ _).symm.trans (congrArg (MonoidalCategoryStruct.tensorHom _)
    (cylinderMor_id Y m).symm))).trans (unionCob_modelIso P X X' Y Y Z hn)

/-- It absorbs a change of model of the second part. -/
theorem unionCob_modelIso_right (P : Union S T U) (X : SmoothModel S) (Y Y' : SmoothModel T)
    (Z : SmoothModel U) {n : U.index → C} {l : S.index → C} {m : T.index → C}
    (hn : n = unionLab P l m) :
    (unionCob P X Y Z hn).hom ≫
        ((⟨X.decorate l⟩ : Cob (cobordismLaws C)) ◁ (modelIso Y Y' m).hom) =
      (unionCob P X Y' Z hn).hom :=
  (whisker_eq _ ((id_tensorHom _ _).symm.trans (congrArg
    (fun q => MonoidalCategoryStruct.tensorHom q (modelIso Y Y' m).hom)
    (cylinderMor_id X l).symm))).trans (unionCob_modelIso P X X Y Y' Z hn)

/-- **Disjoint unions are associative.** -/
theorem unionCob_assoc {A B D X Y Z : ParametrizedSurface} (PX : Union A B X) (PXD : Union X D Z)
    (PY : Union B D Y) (PAY : Union A Y Z)
    (h1 : ∀ z, Equiv.sumAssoc A.surface.carrier B.surface.carrier D.surface.carrier
      (Sum.map PX.homeo id (PXD.homeo z)) = Sum.map id PY.homeo (PAY.homeo z))
    (MA : SmoothModel A) (MB : SmoothModel B) (MD : SmoothModel D) (MX : SmoothModel X)
    (MY : SmoothModel Y) (MZ : SmoothModel Z) {n : Z.index → C} {nX : X.index → C}
    {nY : Y.index → C} {a : A.index → C} {b : B.index → C} {d : D.index → C}
    (hXD : n = unionLab PXD nX d) (hX : nX = unionLab PX a b)
    (hAY : n = unionLab PAY a nY) (hY : nY = unionLab PY b d) :
    (unionCob PXD MX MD MZ hXD).hom ≫
        ((unionCob PX MA MB MX hX).hom ▷ (⟨MD.decorate d⟩ : Cob (cobordismLaws C))) ≫
          (α_ _ _ _).hom =
      (unionCob PAY MA MY MZ hAY).hom ≫
        (⟨MA.decorate a⟩ : Cob (cobordismLaws C)) ◁ (unionCob PY MB MD MY hY).hom := by
  let UX := unionModel PX MA MB
  let UY := unionModel PY MB MD
  let U₁ := unionModel PXD UX MD
  let U₂ := unionModel PAY MA UY
  let g₁ : SurfaceIso (U₁.decorate n) ((MA.decorate a).sum ((MB.decorate b).sum (MD.decorate d))) :=
    ((unionModelIso PXD UX MD hXD).trans ((unionModelIso PX MA MB hX).sumCongr
      (SurfaceIso.refl _))).trans (SurfaceIso.sumAssoc _ _ _)
  let g₂ : SurfaceIso (U₂.decorate n) ((MA.decorate a).sum ((MB.decorate b).sum (MD.decorate d))) :=
    (unionModelIso PAY MA UY hAY).trans
      ((SurfaceIso.refl _).sumCongr (unionModelIso PY MB MD hY))
  have e₁ : (unionCob PXD MX MD MZ hXD).hom ≫
      ((unionCob PX MA MB MX hX).hom ▷ (⟨MD.decorate d⟩ : Cob (cobordismLaws C))) ≫
      (α_ _ _ _).hom = cylinderMor MZ U₁ (Morphism.id Z) n ≫
        Cob.ofIso (S := ⟨U₁.decorate n⟩)
          (T := ⟨(MA.decorate a).sum ((MB.decorate b).sum (MD.decorate d))⟩) g₁ :=
    (whisker_eq _ ((eq_whisker (comp_whiskerRight _ _ _) _).trans (Category.assoc _ _ _))).trans
      ((Category.assoc _ _ _).symm.trans ((eq_whisker
        (unionCob_modelIso_left PXD MX UX MD MZ hXD) _).trans ((Category.assoc _ _ _).trans
          (whisker_eq _ (ofIso_whiskerRight_associator _ _)))))
  have e₂ : (unionCob PAY MA MY MZ hAY).hom ≫
      ((⟨MA.decorate a⟩ : Cob (cobordismLaws C)) ◁ (unionCob PY MB MD MY hY).hom) =
      cylinderMor MZ U₂ (Morphism.id Z) n ≫
        Cob.ofIso (S := ⟨U₂.decorate n⟩)
          (T := ⟨(MA.decorate a).sum ((MB.decorate b).sum (MD.decorate d))⟩) g₂ :=
    (whisker_eq _ (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((eq_whisker
        (unionCob_modelIso_right PAY MA MY UY MZ hAY) _).trans ((Category.assoc _ _ _).trans
          (whisker_eq _ (ofIso_whiskerLeft _ _)))))
  have hg : ∀ z, g₁.toDiffeomorph (U₁.homeo z) = g₂.toDiffeomorph (U₂.homeo z) := fun z => by
    refine (?_ : _ = Sum.map MA.homeo (Sum.map MB.homeo MD.homeo) (Equiv.sumAssoc A.surface.carrier
      B.surface.carrier D.surface.carrier (Sum.map PX.homeo id (PXD.homeo z)))).trans
      ((congrArg (Sum.map MA.homeo (Sum.map MB.homeo MD.homeo)) (h1 z)).trans ?_)
    · show ClosedOrientedManifold.sumAssoc MA.surface MB.surface MD.surface
        (Sum.map id id ((UX.homeo.sumCongr MD.homeo) (PXD.homeo z))) = _
      generalize PXD.homeo z = w
      rcases w with q | q
      · show ClosedOrientedManifold.sumAssoc MA.surface MB.surface MD.surface
            (Sum.inl (Sum.map MA.homeo MB.homeo (PX.homeo q))) =
          Sum.map MA.homeo (Sum.map MB.homeo MD.homeo) (Equiv.sumAssoc A.surface.carrier
            B.surface.carrier D.surface.carrier (Sum.inl (PX.homeo q)))
        generalize PX.homeo q = v
        rcases v with v | v <;> rfl
      · rfl
    · show _ = Sum.map id id ((MA.homeo.sumCongr UY.homeo) (PAY.homeo z))
      generalize PAY.homeo z = w
      rcases w with q | q <;> rfl
  exact (e₁.trans (whisker_eq _ (modelIso_comp_ofIso U₁ U₂ n g₁ g₂ hg).symm)).trans
    (((Category.assoc _ _ _).symm.trans
      (eq_whisker (cylinderMor_comp_id MZ U₁ U₂ (Morphism.id Z) n) _)).trans e₂.symm)

/-- **Disjoint unions are symmetric.** -/
theorem unionCob_comm (P : Union S T U) (P' : Union T S U)
    (h : ∀ x, P'.homeo x = (P.homeo x).swap) (X : SmoothModel S) (Y : SmoothModel T)
    (Z : SmoothModel U) {n : U.index → C} {l : S.index → C} {m : T.index → C}
    (hn : n = unionLab P l m) (hn' : n = unionLab P' m l) :
    (unionCob P X Y Z hn).hom ≫
        (β_ (⟨X.decorate l⟩ : Cob (cobordismLaws C)) ⟨Y.decorate m⟩).hom =
      (unionCob P' Y X Z hn').hom := by
  let g₁ := (unionModelIso P X Y hn).trans (SurfaceIso.sumComm (X.decorate l) (Y.decorate m))
  have hg : ∀ z, g₁.toDiffeomorph ((unionModel P X Y).homeo z) =
      (unionModelIso P' Y X hn').toDiffeomorph ((unionModel P' Y X).homeo z) := fun z => by
    show ClosedOrientedManifold.sumComm X.surface Y.surface
        ((X.homeo.sumCongr Y.homeo) (P.homeo z)) = (Y.homeo.sumCongr X.homeo) (P'.homeo z)
    rw [h]
    rcases P.homeo z with p | p <;> rfl
  refine (Category.assoc _ _ _).trans ((whisker_eq _ ((Cob.ofIso_comp_ofIso (L := cobordismLaws C)
    (S := ⟨(unionModel P X Y).decorate n⟩) (T := ⟨(X.decorate l).sum (Y.decorate m)⟩)
    (U := ⟨(Y.decorate m).sum (X.decorate l)⟩) _ _).trans
      (modelIso_comp_ofIso _ _ n g₁ _ hg).symm)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (eq_whisker (cylinderMor_comp_id Z _ _ (Morphism.id U) n) _)

/-- A model of a surface without points has none. -/
theorem isEmpty_model [IsEmpty S.surface.carrier] (Z : SmoothModel S) :
    IsEmpty Z.surface.carrier :=
  Z.homeo.symm.toEquiv.isEmpty

/-- **A surface without points as the unit.** -/
def emptyCob [IsEmpty S.surface.carrier] (Z : SmoothModel S) (n : S.index → C) :
    (⟨Z.decorate n⟩ : Cob (cobordismLaws C)) ≅ 𝟙_ (Cob (cobordismLaws C)) :=
  have : IsEmpty (Z.decorate n).surface.carrier := isEmpty_model Z
  Cob.isoMk (S := ⟨Z.decorate n⟩) (T := ⟨DecoratedSurface.empty⟩)
    (DGGPR.Spanning.surfaceIsoOfIsEmpty (Z.decorate n)).symm

/-- The cobordism of a morphism of integer zero respects this. -/
theorem cylinderMor_emptyCob [IsEmpty S.surface.carrier] [IsEmpty T.surface.carrier]
    (X : SmoothModel S) (Y : SmoothModel T) (f : Morphism S T) (hw : f.weight = 0)
    (n : T.index → C) :
    cylinderMor X Y f n ≫ (emptyCob Y n).hom = (emptyCob X fun i => n (f.perm i)).hom := by
  obtain ⟨h, hc⟩ := Quot.exists_rep f.isotopyClass
  have : IsEmpty (X.decorate fun i => n (f.perm i)).surface.carrier := isEmpty_model X
  have : IsEmpty (Y.decorate n).surface.carrier := isEmpty_model Y
  rw [cylinderMor_eq_ofIso f n hc hw
    ((DGGPR.Spanning.surfaceIsoOfIsEmpty (X.decorate fun i => n (f.perm i))).symm.trans
      (DGGPR.Spanning.surfaceIsoOfIsEmpty (Y.decorate n)))
    (SmoothModel.represents_of_eq fun z => isEmptyElim z)]
  exact (Cob.ofIso_comp_ofIso (L := cobordismLaws C)
    (S := ⟨X.decorate fun i => n (f.perm i)⟩) (T := ⟨Y.decorate n⟩)
    (U := ⟨DecoratedSurface.empty⟩) _ _).trans
      (congrArg Cob.ofIso (SurfaceIso.ext_apply fun x => isEmptyElim x))

/-- **The empty surface is the unit.** -/
theorem unionCob_empty {E : ParametrizedSurface} [IsEmpty E.surface.carrier] (P : Union S E S)
    (h : ∀ x, P.homeo x = Sum.inl x) (X : SmoothModel S) (Y : SmoothModel E) (Z : SmoothModel S)
    {n : S.index → C} {m : E.index → C} (hn : n = unionLab P n m) :
    (unionCob P X Y Z hn).hom ≫
      ((⟨X.decorate n⟩ : Cob (cobordismLaws C)) ◁ (emptyCob Y m).hom) ≫ (ρ_ _).hom =
      (modelIso Z X n).hom := by
  have : IsEmpty (Y.decorate m).surface.carrier := isEmpty_model Y
  let g₁ := ((unionModelIso P X Y hn).trans ((SurfaceIso.refl (X.decorate n)).sumCongr
    (DGGPR.Spanning.surfaceIsoOfIsEmpty (Y.decorate m)).symm)).trans
      (SurfaceIso.sumEmpty (X.decorate n))
  have hg : ∀ z, g₁.toDiffeomorph ((unionModel P X Y).homeo z) =
      (SurfaceIso.refl (X.decorate n)).toDiffeomorph (X.homeo z) := fun z => by
    show g₁.toDiffeomorph ((X.homeo.sumCongr Y.homeo) (P.homeo z)) = X.homeo z
    rw [h]
    rfl
  refine (Category.assoc _ _ _).trans ((whisker_eq _ ((ofIso_whiskerLeft_rightUnitor _ _).trans
    (modelIso_comp_ofIso (unionModel P X Y) X n g₁ (SurfaceIso.refl _) hg).symm)).trans ?_)
  exact (whisker_eq _ ((whisker_eq _ (Cob.ofIso_refl _)).trans (Category.comp_id _))).trans
    (cylinderMor_comp_id Z _ X (Morphism.id S) n)

end BordismPresentation.ModularFunctor

end
