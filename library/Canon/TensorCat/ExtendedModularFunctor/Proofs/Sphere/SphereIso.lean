/-
The spaces of spheres with simple labels.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BraidMove
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.EmptySphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Space

/-!
# The spaces of spheres

The ball with a coupon, on the sphere placed at a word and read in the chosen model, identifies
the morphisms from the unit into the product of the labels with the space of a standard sphere.
Without holes the coupon is closed by a roof coloured by the unit.  These are the spheres of the
modular functor on simple labels, with their twist and braiding moves.

## Main definitions

* `BordismPresentation.ModularFunctor.sphereVec`: the vector of a morphism into the word.
* `BordismPresentation.ModularFunctor.HasInvariantValue.sphereEquiv`: its inverse on the spaces
  of simply labelled spheres.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.sphereEquiv_map`,
  `sphereEquiv_twist`, `sphereEquiv_braiding`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function BordismB BordismB.ParametrizedSurface RibbonGraphB CategoryTheory
  MonoidalCategory TensorCat
open DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Composing with an identification is bijective. -/
theorem bijective_rightComp_eqToHom [Preadditive C] [Linear ℂ C] {X Y Z : C} (e : X = Y) :
    Bijective (Linear.rightComp ℂ Z (eqToHom e)) := by
  subst e
  exact ⟨fun a b h => by simpa using h, fun a => ⟨a, by simp⟩⟩

/-- The roof over one point coloured by the unit. -/
def unitRoof : RibbonDiagramB C (FreeMonoidalCategory.of ((𝟙_ C), true))
    FreeMonoidalCategory.unit :=
  RibbonDiagramB.coupon _ _ (𝟙 (𝟙_ C))

variable {S T : ParametrizedSurface} {n : ℕ}

/-- **The same sphere twice.** A morphism that is the identity between two standard spheres
matches the two placed rows. -/
theorem cylinderMor_model_eq (π : Placement n) (P : StandardSphere S n) (Q : StandardSphere T n)
    (f : Morphism S T) {h : S.surface.carrier ≃ₜ T.surface.carrier} (hf : f.IsRepresentedBy h)
    (hw : f.weight = 0) (he : ∀ z, h (P.model z) = Q.model z) (B : Boundary C) (l : T.index → C)
    (hB : B.pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (f.perm (P.order k)), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB' : B.pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (Q.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    cylinderMor (π.model P) (π.model Q) f l =
      Cob.ofIso (S := ⟨(π.model P).decorate fun i => l (f.perm i)⟩) (T := ⟨faceSphere B⟩)
          (π.placeIso P B (fun i => l (f.perm i)) hB).symm ≫
        Cob.ofIso (S := ⟨faceSphere B⟩) (T := ⟨(π.model Q).decorate l⟩)
          (π.placeIso Q B l hB') := by
  obtain ⟨hh, hq⟩ := hf
  let g : SurfaceIso ((π.model P).decorate fun i => l (f.perm i)) ((π.model Q).decorate l) :=
    (π.placeIso P B (fun i => l (f.perm i)) hB).symm.trans (π.placeIso Q B l hB')
  have hrep : (π.model P).Represents (π.model Q) ⟨h, hh⟩ g.toDiffeomorph := by
    refine ⟨⟨fun p => p.2, continuous_snd⟩, fun t => bijective_id, fun x => ?_, fun x => rfl,
      fun i => Eventually.of_forall fun x t => rfl⟩
    obtain ⟨y, rfl⟩ := (π.homeo P).surjective x
    show π.homeo P y = π.homeo Q (h ((π.homeo P).symm (π.homeo P y)))
    rw [(π.homeo P).symm_apply_apply]
    obtain ⟨z, rfl⟩ := P.model.surjective y
    rw [he]
    induction z using OnePoint.rec with
    | infty => rw [π.homeo_model_infty, π.homeo_model_infty]
    | coe z => rw [π.homeo_model, π.homeo_model]
  rw [cylinderMor_eq_ofIso (X := π.model P) (Y := π.model Q) f l hq hw g hrep,
    Cob.ofIso_comp_ofIso]

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] in
/-- Two cobordisms one after the other act as their composite. -/
theorem map_map_apply (Th : GraphTheory C) {a b c : Cob (cobordismLaws C)} (f : a ⟶ b)
    (g : b ⟶ c) (x : Th.functor.obj a) :
    Th.functor.map g (Th.functor.map f x) = Th.functor.map (f ≫ g) x :=
  (ConcreteCategory.comp_apply _ _ x).symm.trans
    (congrArg (fun φ : Th.functor.obj a ⟶ Th.functor.obj c => φ x) (Th.functor.map_comp f g).symm)

/-- The vector of a morphism into a word on the sphere with the points of its row: the ball with
the morphism on a coupon, under a roof if the word is empty. -/
def wordBall (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th) (hproj : AllProjective C) :
    ∀ L : List C, (𝟙_ C ⟶ tensorWord L) →ₗ[ℂ]
      Th.functor.obj ⟨faceSphere (RibbonDiagramB.boundary (wordRow L))⟩
  | [] => ballMap hproj (Y := FreeMonoidalCategory.of ((𝟙_ C), true)) (List.cons_ne_nil _ _) M
      unitRoof hθ
  | V :: L => ballMap hproj (ends_wordRow_ne_nil (List.cons_ne_nil V L)) M
      (RibbonDiagramB.id (wordRow (V :: L))) hθ ∘ₗ
      Linear.rightComp ℂ (𝟙_ C) (eqToHom (obj_wordRow (V :: L)).symm)

/-- For a word with entries it is the ball with one coupon. -/
theorem wordBall_of_ne_nil (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) {L : List C} (hL : L ≠ []) :
    wordBall M hθ hproj L = ballMap hproj (ends_wordRow_ne_nil hL) M
        (RibbonDiagramB.id (wordRow L)) hθ ∘ₗ
      Linear.rightComp ℂ (𝟙_ C) (eqToHom (obj_wordRow L).symm) := by
  cases L with
  | nil => contradiction
  | cons V L => rfl

/-- The vector of a morphism into a word on a placed sphere. -/
def placedVec (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th) (hproj : AllProjective C)
    (P : StandardSphere S n) (l : S.index → C) (L : List C)
    (hB : (RibbonDiagramB.boundary (wordRow L)).pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), (wordPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    (𝟙_ C ⟶ tensorWord L) →ₗ[ℂ] Th.functor.obj ⟨(wordModel P).decorate l⟩ :=
  (Th.functor.map (Cob.ofIso (S := ⟨faceSphere (RibbonDiagramB.boundary (wordRow L))⟩)
      (T := ⟨(wordModel P).decorate l⟩) ((wordPlacement n).placeIso P _ l hB))).hom.hom ∘ₗ
    wordBall M hθ hproj L

/-- Equal words give one vector. -/
theorem placedVec_congr (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (l : S.index → C) {L L' : List C}
    (e : L = L')
    (hB : (RibbonDiagramB.boundary (wordRow L)).pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), (wordPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB' : (RibbonDiagramB.boundary (wordRow L')).pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), (wordPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (u : 𝟙_ C ⟶ tensorWord L) :
    placedVec M hθ hproj P l L hB u =
      placedVec M hθ hproj P l L' hB' (u ≫ eqToHom (congrArg tensorWord e)) := by
  subst e
  simp

/-- On a sphere with holes it is the vector of the word. -/
theorem placedVec_eq_wordVec (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (l : S.index → C) (hn : n ≠ 0)
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k))) :
    placedVec M hθ hproj P l _ (boundary_wordRow_ofFn P l) u = wordVec P l M hθ hproj hn u :=
  congrArg (Th.functor.map _)
    (LinearMap.congr_fun (wordBall_of_ne_nil M hθ hproj (ofFn_order_ne_nil P l hn)) u)

/-- **The vector of a morphism into the word** in the space of a standard sphere. -/
def sphereVec (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th) (hproj : AllProjective C)
    (P : StandardSphere S n) (l : S.index → C) :
    (𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k))) →ₗ[ℂ]
      Th.functor.obj ⟨(model S).decorate l⟩ :=
  (Th.functor.map (cylinderMor (wordModel P) (model S) (Morphism.id S) l)).hom.hom ∘ₗ
    placedVec M hθ hproj P l _ (boundary_wordRow_ofFn P l)

/-- On a sphere with holes it is the vector of the word, read in the chosen model. -/
theorem sphereVec_apply (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (l : S.index → C) (hn : n ≠ 0)
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k))) :
    sphereVec M hθ hproj P l u =
      Th.functor.map (cylinderMor (wordModel P) (model S) (Morphism.id S) l)
        (wordVec P l M hθ hproj hn u) :=
  congrArg (Th.functor.map _) (placedVec_eq_wordVec M hθ hproj P l hn u)

/-- A morphism read in the models follows what it does at the words. -/
theorem map_cylinderMor_sphereVec (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (Q : StandardSphere T n)
    (f : Morphism S T) (l : T.index → C)
    {u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (f.perm (P.order k)))}
    {v : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (Q.order k))}
    (key : Th.functor.map (cylinderMor (wordModel P) (wordModel Q) f l)
        (placedVec M hθ hproj P (fun i => l (f.perm i)) _
          (boundary_wordRow_ofFn P fun i => l (f.perm i)) u) =
      placedVec M hθ hproj Q l _ (boundary_wordRow_ofFn Q l) v) :
    Th.functor.map (cylinderMor (model S) (model T) f l)
        (sphereVec M hθ hproj P (fun i => l (f.perm i)) u) =
      sphereVec M hθ hproj Q l v := by
  show Th.functor.map _ (Th.functor.map _ _) = Th.functor.map _ _
  refine Eq.trans ?_ (congrArg (Th.functor.map _) key)
  exact (map_map_apply Th _ _ _).trans ((congrArg (fun φ => Th.functor.map φ _)
    ((cylinderMor_id_comp _ _ _ f l).trans (cylinderMor_comp_id _ _ _ f l).symm)).trans
      (map_map_apply Th _ _ _).symm)

end General

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {D : ℂ}
  {Th : GraphTheory C} {S T : ParametrizedSurface} {n : ℕ}

/-- **The balls are a basis** of the space of a standard sphere. -/
theorem HasInvariantValue.bijective_sphereVec (h : IsModular ℂ θ)
    (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) (hproj : AllProjective C) (P : StandardSphere S n)
    (l : S.index → C) : Bijective (sphereVec M hθ hproj P l) := by
  have hmap : ∀ {X Y : Cob (cobordismLaws C)} (g : X ⟶ Y) [IsIso g],
      Bijective (Th.functor.map g).hom.hom := fun g _ =>
    (FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (asIso g))).bijective
  have := isIso_cylinderMor (wordModel P) (model S) (Morphism.id S) l
  refine (hmap _).comp ?_
  have : IsIso (Cob.ofIso (L := cobordismLaws C)
      (S := ⟨faceSphere (RibbonDiagramB.boundary
        (wordRow (List.ofFn fun k => l (P.order k))))⟩)
      (T := ⟨(wordModel P).decorate l⟩)
      ((wordPlacement n).placeIso P _ l (boundary_wordRow_ofFn P l))) :=
    (Cob.isoMk _).isIso_hom
  refine (hmap _).comp ?_
  generalize (List.ofFn fun k => l (P.order k)) = L
  cases L with
  | nil =>
    have : IsIso (RibbonDiagramB.eval θ (unitRoof (C := C))) := IsIso.id (𝟙_ C)
    exact hT.bijective_ballMap_roof h hD hθ hproj M (Y := FreeMonoidalCategory.of ((𝟙_ C), true))
      (List.cons_ne_nil _ _) unitRoof
  | cons V L =>
    exact (hT.bijective_ballMap h hD hθ hproj M (ends_wordRow_ne_nil (List.cons_ne_nil V L))
        (isPlacedRow_wordRow (List.ofFn_get (V :: L)).symm)).comp
      (bijective_rightComp_eqToHom (obj_wordRow (V :: L)).symm)

/-- **The space of a standard sphere with simple labels** consists of the morphisms from the unit
into the product of the labels. -/
def HasInvariantValue.sphereEquiv (h : IsModular ℂ θ) (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (P : StandardSphere S n) (l : S.index → TensorCat.SimpleClass C) :
    Th.space S l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (l (P.order k)).out)) :=
  (LinearEquiv.ofBijective (sphereVec M hθ (allProjective h) P fun i => (l i).out)
    (hT.bijective_sphereVec h hD M hθ _ P _)).symm

/-- Its inverse is the vector. -/
theorem HasInvariantValue.sphereEquiv_symm_apply (h : IsModular ℂ θ)
    (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) (P : StandardSphere S n) (l : S.index → TensorCat.SimpleClass C)
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => (l (P.order k)).out)) :
    (hT.sphereEquiv h hD M hθ P l).symm u =
      sphereVec M hθ (allProjective h) P (fun i => (l i).out) u :=
  rfl

/-- The spheres follow a morphism whose action on the vectors is known. -/
theorem HasInvariantValue.sphereEquiv_spaceMap (h : IsModular ℂ θ)
    (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) (P : StandardSphere S n) (Q : StandardSphere T n)
    (f : Morphism S T) (l : T.index → TensorCat.SimpleClass C)
    (F : (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (l (f.perm (P.order k))).out)) →
      (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (l (Q.order k)).out)))
    (hF : ∀ u, Th.functor.map (cylinderMor (wordModel P) (wordModel Q) f fun i => (l i).out)
        (placedVec M hθ (allProjective h) P (fun i => (l (f.perm i)).out) _
          (boundary_wordRow_ofFn P fun i => (l (f.perm i)).out) u) =
      placedVec M hθ (allProjective h) Q (fun i => (l i).out) _
        (boundary_wordRow_ofFn Q fun i => (l i).out) (F u))
    (x : Th.space S fun i => l (f.perm i)) :
    hT.sphereEquiv h hD M hθ Q l (Th.spaceMap f l x) =
      F (hT.sphereEquiv h hD M hθ P _ x) := by
  obtain ⟨u, rfl⟩ := (hT.sphereEquiv h hD M hθ P fun i => l (f.perm i)).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply, GraphTheory.spaceMap_apply,
    sphereEquiv_symm_apply, sphereEquiv_symm_apply]
  exact map_cylinderMor_sphereVec M hθ _ P Q f (fun i => (l i).out) (hF u)

/-- **The identifications do not depend on the model of the sphere.** -/
theorem HasInvariantValue.sphereEquiv_map (h : IsModular ℂ θ) (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (P : StandardSphere S n) (Q : StandardSphere T n) (f : Morphism S T)
    {g : S.surface.carrier ≃ₜ T.surface.carrier} (hf : f.IsRepresentedBy g) (hw : f.weight = 0)
    (hg : ∀ z, g (P.model z) = Q.model z) (hperm : ∀ k, f.perm (P.order k) = Q.order k)
    (l : T.index → TensorCat.SimpleClass C)
    (hl : (List.ofFn fun k => (l (f.perm (P.order k))).out) =
      List.ofFn fun k => (l (Q.order k)).out)
    (x : Th.space S fun i => l (f.perm i)) :
    hT.sphereEquiv h hD M hθ Q l (Th.spaceMap f l x) =
      hT.sphereEquiv h hD M hθ P _ x ≫ eqToHom (congrArg tensorWord hl) := by
  refine hT.sphereEquiv_spaceMap h hD M hθ P Q f l (· ≫ eqToHom (congrArg tensorWord hl))
    (fun u => ?_) x
  set L := List.ofFn fun k => (l (f.perm (P.order k))).out
  have hB := boundary_wordRow_ofFn P fun i => (l (f.perm i)).out
  have hB' : (RibbonDiagramB.boundary (wordRow L)).pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), (wordPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        (l (Q.order k)).out, true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) := by
    rw [hB]
    simp only [hperm]
  rw [← placedVec_congr M hθ _ Q (fun i => (l i).out) hl hB',
    cylinderMor_model_eq (wordPlacement n) P Q f hf hw hg _ (fun i => (l i).out) hB hB']
  show Th.functor.map _ (Th.functor.map _ _) = Th.functor.map _ _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Category.assoc, Cob.ofIso_comp_ofIso,
    SurfaceIso.trans_symm, Cob.ofIso_refl, Category.id_comp]

/-- **The twist move** on the spheres. -/
theorem HasInvariantValue.sphereEquiv_twist (h : IsModular ℂ θ) (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (P : StandardSphere S n) (A : List C) (V : C) (B : List C) (f : Morphism S S)
    {g : S.surface.carrier ≃ₜ S.surface.carrier} (hf : f.IsRepresentedBy g) (hw : f.weight = 0)
    (ht : P.IsTurnAt A.length g) (l : S.index → TensorCat.SimpleClass C)
    (hs : (List.ofFn fun k => (l (f.perm (P.order k))).out) = A ++ V :: B)
    (htl : A ++ V :: B = List.ofFn fun k => (l (P.order k)).out)
    (x : Th.space S fun i => l (f.perm i)) :
    hT.sphereEquiv h hD M hθ P l (Th.spaceMap f l x) =
      hT.sphereEquiv h hD M hθ P _ x ≫ eqToHom (congrArg tensorWord hs) ≫
        twistAt θ A V B ≫ eqToHom (congrArg tensorWord htl) := by
  have hn : n ≠ 0 := fun e => by simpa [e] using congrArg List.length htl
  refine hT.sphereEquiv_spaceMap h hD M hθ P P f l (· ≫ eqToHom (congrArg tensorWord hs) ≫
    twistAt θ A V B ≫ eqToHom (congrArg tensorWord htl)) (fun u => ?_) x
  refine ((congrArg (Th.functor.map _)
    (placedVec_eq_wordVec M hθ _ P (fun i => (l (f.perm i)).out) hn u)).trans ?_).trans
    (placedVec_eq_wordVec M hθ _ P _ hn _).symm
  exact map_cylinderMor_twist M hθ (allProjective h) P A V B f hf hw ht (fun i => (l i).out) hn
    hs htl u

/-- **The braiding move** on the spheres. -/
theorem HasInvariantValue.sphereEquiv_braiding (h : IsModular ℂ θ)
    (hD : D ^ 2 = premodularDim ℂ θ) (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model)
    (hθ : RespectsEval θ Th) (P : StandardSphere S n) (Q : StandardSphere T n)
    (A : List C) (V W : C) (B : List C) (f : Morphism S T)
    {g : S.surface.carrier ≃ₜ T.surface.carrier} (hf : f.IsRepresentedBy g) (hw : f.weight = 0)
    (ht : P.IsHalfTwistAt Q A.length g) (l : T.index → TensorCat.SimpleClass C)
    (hs : (List.ofFn fun k => (l (f.perm (P.order k))).out) = A ++ V :: W :: B)
    (htl : A ++ W :: V :: B = List.ofFn fun k => (l (Q.order k)).out)
    (x : Th.space S fun i => l (f.perm i)) :
    hT.sphereEquiv h hD M hθ Q l (Th.spaceMap f l x) =
      hT.sphereEquiv h hD M hθ P _ x ≫ eqToHom (congrArg tensorWord hs) ≫
        braidAt A V W B ≫ eqToHom (congrArg tensorWord htl) := by
  have hn : n ≠ 0 := fun e => by simpa [e] using congrArg List.length htl
  refine hT.sphereEquiv_spaceMap h hD M hθ P Q f l (· ≫ eqToHom (congrArg tensorWord hs) ≫
    braidAt A V W B ≫ eqToHom (congrArg tensorWord htl)) (fun u => ?_) x
  refine ((congrArg (Th.functor.map _)
    (placedVec_eq_wordVec M hθ _ P (fun i => (l (f.perm i)).out) hn u)).trans ?_).trans
    (placedVec_eq_wordVec M hθ _ Q _ hn _).symm
  exact map_cylinderMor_braiding M hθ (allProjective h) P Q A V W B f hf hw ht
    (fun i => (l i).out) hn hs htl u

end BordismPresentation.ModularFunctor

end
