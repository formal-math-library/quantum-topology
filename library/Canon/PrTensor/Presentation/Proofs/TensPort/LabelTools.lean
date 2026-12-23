import Canon.PrTensor.Presentation.Proofs.TensPort.Arrows
import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.HoCat
import Canon.TensorCat.TC.Presentation

/-!
# Labels from strict cells

Equivalence of images of objects, composite arrows from strict composites, and symmetric families
of products from strict cells.
-/

noncomputable section

universe u w

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (mapHom mapCell₁)

namespace BraidedDualizability.BrTensModel.Universe

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

section

/-- The exchange of the two points of `⟨2⟩`. -/
def exchangePoints : Canon.SegalGamma.mk 2 ⟶ Canon.SegalGamma.mk 2 :=
  ⟨fun i : Fin 2 ↦ some (Fin.rev i)⟩

end

section


variable {n : ℕ} {A B : NUpleSimplicialSpace.{u} n}

/-- Along a weak homotopy equivalence of spaces of objects into a complete space, objects have
equivalent images exactly when they lie in one path component. -/
theorem isEquivalentObj_objMap_iff (hB : IsCompleteNFoldSegal B) (φ : A ⟶ B)
    (hφ : IsWeakEquivalence (φ.app (op (zeroIndex n)))) (a b : A.Obj) :
    IsEquivalentObj B (objMap φ a) (objMap φ b) ↔ SSet.π₀.mk a = SSet.π₀.mk b :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).trans
    ⟨fun h => (HigherCat.IsWeakEquivalence.bijective_mapπ₀ hφ).1 h,
      fun h => congrArg (SSet.mapπ₀ (φ.app (op (zeroIndex n)))) h⟩

/-- Along a weak homotopy equivalence of spaces of objects into a complete space, a family that
meets every path component gives every object up to equivalence. -/
theorem exists_isEquivalentObj_objMap (hB : IsCompleteNFoldSegal B) (φ : A ⟶ B)
    (hφ : IsWeakEquivalence (φ.app (op (zeroIndex n)))) {ι : Sort*} {v : ι → A.Obj}
    (hv : Function.Surjective fun i => SSet.π₀.mk (v i)) (b : B.Obj) :
    ∃ i, IsEquivalentObj B (objMap φ (v i)) b := by
  obtain ⟨c, hc⟩ := (HigherCat.IsWeakEquivalence.bijective_mapπ₀ hφ).2 (SSet.π₀.mk b)
  obtain ⟨i, rfl⟩ := hv c
  exact ⟨i, (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).2 hc⟩

end

section


variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The image of a strict triangle along a map into a complete space exhibits the image of its
long face as a composite of the images of the two others. -/
theorem isCompositeArrow_of_isComposite (φ : X ⟶ Y) (hY : IsCompleteNFoldSegal Y) {x y z : X.Obj}
    {f : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {g : (Canon.MultiSimplicialSpace.Hom y z).Object}
    {h : (Canon.MultiSimplicialSpace.Hom x z).Object}
    {σ : Canon.MultiSimplicialSpace.Simplices X 2}
    (hσ : Canon.MultiSimplicialSpace.IsComposite f g h σ) :
    TensorCat.IsCompositeArrow Y (objMap (homToMap φ x y) f) (objMap (homToMap φ y z) g)
      (objMap (homToMap φ x z) h) := by
  refine ⟨objMap (compSpaceMap φ x y z) (objMap (triTo x y z) (triObj σ hσ)), ?_, ?_, ?_⟩
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hY _ _) _ _).2 (congrArg SSet.π₀.mk ?_)
    exact (congrArg (fun ψ => objMap ψ (objMap (triTo x y z) (triObj σ hσ)))
        (compSpaceMap_comp_compFirst φ x y z)).trans
      (congrArg (objMap (homSpaceMap φ x y))
        ((congrArg (fun ψ => objMap ψ (triObj σ hσ)) (triTo_comp_compFirst x y z)).trans
          (congrArg (objMap (homTo X x y)) (objMap_triFace₂_triObj σ hσ))))
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hY _ _) _ _).2 (congrArg SSet.π₀.mk ?_)
    exact (congrArg (fun ψ => objMap ψ (objMap (triTo x y z) (triObj σ hσ)))
        (compSpaceMap_comp_compSecond φ x y z)).trans
      (congrArg (objMap (homSpaceMap φ y z))
        ((congrArg (fun ψ => objMap ψ (triObj σ hσ)) (triTo_comp_compSecond x y z)).trans
          (congrArg (objMap (homTo X y z)) (objMap_triFace₀_triObj σ hσ))))
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hY _ _) _ _).2 (congrArg SSet.π₀.mk ?_)
    exact (congrArg (fun ψ => objMap ψ (objMap (triTo x y z) (triObj σ hσ)))
        (compSpaceMap_comp_compComposite φ x y z)).trans
      (congrArg (objMap (homSpaceMap φ x z))
        ((congrArg (fun ψ => objMap ψ (triObj σ hσ)) (triTo_comp_compComposite x y z)).trans
          (congrArg (objMap (homTo X x z)) (objMap_triFace₁_triObj σ hσ))))

end

section


variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The class in the homotopy category of a morphism of the strict space of morphisms. -/
def homClass {x y : X.Obj} (v : (Canon.MultiSimplicialSpace.Hom x y).Object) :
    hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.homMk (objMap (homTo X x y) v)

/-- A map sends the class of a strict morphism to the class of its image. -/
theorem hoCat_map_homClass (f : X ⟶ Y) {x y : X.Obj}
    (v : (Canon.MultiSimplicialSpace.Hom x y).Object) :
    (hoCat.map f).map (homClass v) = homClass (objMap (mapHom f x y) v) :=
  (hoCat.map_map_homMk f _).trans
    (congrArg hoCat.homMk (congrArg (fun φ => objMap φ v) (mapHom_comp_homTo f x y)).symm)

/-- Strict morphisms with equal underlying cells have the same class, up to the equalities of
their ends. -/
theorem homClass_comp_eqToHom {x y x' y' : X.Obj} (hx : x = x') (hy : y = y')
    {v : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {v' : (Canon.MultiSimplicialSpace.Hom x' y').Object} (h : v.1 = v'.1) :
    homClass v ≫ eqToHom (congrArg hoCat.mk hy) =
      eqToHom (congrArg hoCat.mk hx) ≫ homClass v' := by
  subst hx hy
  obtain rfl := Subtype.ext h
  simp

/-- The image of a class under a map, between given ends, is the class of a morphism with the
image cell. -/
theorem hoCat_map_homClass_comp_eqToHom (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y')
    {v : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {v' : (Canon.MultiSimplicialSpace.Hom x' y').Object} (h : mapCell₁ f v.1 = v'.1)
    {m : hoCat.mk x' ⟶ hoCat.mk y'} (hm : homClass v' = m) :
    (hoCat.map f).map (homClass v) ≫ eqToHom (congrArg hoCat.mk hy) =
      eqToHom (congrArg hoCat.mk hx) ≫ m := by
  rw [hoCat_map_homClass, ← hm]
  exact homClass_comp_eqToHom hx hy h

/-- A strict morphism whose arrow is equivalent to another arrow has the class of that arrow. -/
theorem homClass_eq_homMk {x y : X.Obj} {v : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {a : (X.homSpace x y).Obj} (h : IsEquivalentObj (X.homSpace x y) (objMap (homTo X x y) v) a) :
    homClass v = hoCat.homMk a :=
  congrArg (fun q => (CategoryTheory.Quotient.functor (hoRel X)).map
    ((Paths.of (HoQuiver X)).map q)) (Quot.sound h)

variable {A : Canon.GammaSpace.{u} (n + 1)}

/-- The functor between the two forms of Segal's category takes the map that sends both points
to one to the map of the product of a pair. -/
theorem toCanonGamma_map_foldMorphism :
    toCanonGamma.map TensorCat.foldMorphism = ⟨fun _ : Fin 2 => some (0 : Fin 1)⟩ := by
  apply Canon.SegalGamma.Hom.ext
  funext i
  fin_cases i <;> rfl

/-- The functor between the two forms of Segal's category takes the exchange to the exchange. -/
theorem toCanonGamma_map_swapMorphism :
    toCanonGamma.map TensorCat.swapMorphism = exchangePoints := by
  apply Canon.SegalGamma.Hom.ext
  funext i
  fin_cases i <;> rfl

/-- The first Segal map of the induced functor is the first component of a pair. -/
theorem ofGammaSpace_map_segalMorphism_zero :
    (ofGammaSpace A).map (SegalGamma.segalMorphism 2 0) = A.pairFst :=
  congrArg (fun g => A.levels.map g) (toCanonGamma_map_segalMorphism 2 0)

/-- The second Segal map of the induced functor is the second component of a pair. -/
theorem ofGammaSpace_map_segalMorphism_one :
    (ofGammaSpace A).map (SegalGamma.segalMorphism 2 1) = A.pairSnd :=
  congrArg (fun g => A.levels.map g) (toCanonGamma_map_segalMorphism 2 1)

/-- The monoidal product of the induced functor is the product of a pair. -/
theorem ofGammaSpace_map_foldMorphism :
    (ofGammaSpace A).map TensorCat.foldMorphism = A.pairMul :=
  congrArg (fun g => A.levels.map g) toCanonGamma_map_foldMorphism

/-- The exchange of the induced functor is that of the diagram. -/
theorem ofGammaSpace_map_swapMorphism :
    (ofGammaSpace A).map TensorCat.swapMorphism = A.levelMap exchangePoints :=
  congrArg (fun g => A.levels.map g) toCanonGamma_map_swapMorphism

section Family

variable {Φ : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}
  {F G K : T → (Φ.obj (1 : ℕ)).Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' → ((Φ.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
  {Gm : ∀ {τ τ' : T}, S τ τ' → ((Φ.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
  {Km : ∀ {τ τ' : T}, S τ τ' → ((Φ.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
  {Fb : ∀ β : B, ((Φ.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
  {Gb : ∀ β : B, ((Φ.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
  {Kb : ∀ β : B, ((Φ.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}

/-- For a functor from Segal's category: objects over two points with the given components and
products, strict morphisms between them whose components and products have the given classes, and
strict morphisms from the exchanged objects with the given classes make a symmetric family of
monoidal products. -/
theorem isSymmetricTensorFamily_of_strict (hΦ : IsSymmetricMonoidal Φ) (t : T → (Φ.obj (2 : ℕ)).Obj)
    (hF : ∀ τ, objMap (Φ.map (SegalGamma.segalMorphism 2 0)) (t τ) = F τ)
    (hG : ∀ τ, objMap (Φ.map (SegalGamma.segalMorphism 2 1)) (t τ) = G τ)
    (hK : ∀ τ, objMap (Φ.map TensorCat.foldMorphism) (t τ) = K τ)
    (hs : ∀ {τ τ' : T} (s : S τ τ'),
      ∃ (v : (Canon.MultiSimplicialSpace.Hom (t τ) (t τ')).Object)
        (v₁ : (Canon.MultiSimplicialSpace.Hom (F τ) (F τ')).Object)
        (v₂ : (Canon.MultiSimplicialSpace.Hom (G τ) (G τ')).Object)
        (v₃ : (Canon.MultiSimplicialSpace.Hom (K τ) (K τ')).Object),
        (mapCell₁ (Φ.map (SegalGamma.segalMorphism 2 0)) v.1 = v₁.1 ∧
            homClass v₁ = hoCat.homMk (Fm s)) ∧
          (mapCell₁ (Φ.map (SegalGamma.segalMorphism 2 1)) v.1 = v₂.1 ∧
              homClass v₂ = hoCat.homMk (Gm s)) ∧
            (mapCell₁ (Φ.map TensorCat.foldMorphism) v.1 = v₃.1 ∧
              homClass v₃ = hoCat.homMk (Km s)))
    (hb : ∀ β : B,
      ∃ (v : (Canon.MultiSimplicialSpace.Hom (objMap (Φ.map TensorCat.swapMorphism) (t (l β)))
          (t (r β))).Object)
        (v₁ : (Canon.MultiSimplicialSpace.Hom (G (l β)) (F (r β))).Object)
        (v₂ : (Canon.MultiSimplicialSpace.Hom (F (l β)) (G (r β))).Object)
        (v₃ : (Canon.MultiSimplicialSpace.Hom (K (l β)) (K (r β))).Object),
        (mapCell₁ (Φ.map (SegalGamma.segalMorphism 2 0)) v.1 = v₁.1 ∧
            homClass v₁ = hoCat.homMk (Fb β)) ∧
          (mapCell₁ (Φ.map (SegalGamma.segalMorphism 2 1)) v.1 = v₂.1 ∧
              homClass v₂ = hoCat.homMk (Gb β)) ∧
            (mapCell₁ (Φ.map TensorCat.foldMorphism) v.1 = v₃.1 ∧
              homClass v₃ = hoCat.homMk (Kb β))) :
    TensorCat.IsSymmetricTensorFamily Φ l r F G K Fm Gm Km Fb Gb Kb := by
  refine ⟨hΦ, fun τ => hoCat.mk (t τ), fun τ => eqToIso (congrArg hoCat.mk (hF τ)),
    fun τ => eqToIso (congrArg hoCat.mk (hG τ)), fun τ => eqToIso (congrArg hoCat.mk (hK τ)),
    fun {τ τ'} s => ?_, fun β => ?_⟩
  · obtain ⟨v, v₁, v₂, v₃, ⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩, h₃, h₃'⟩ := hs s
    exact ⟨homClass v, hoCat_map_homClass_comp_eqToHom _ (hF τ) (hF τ') h₁ h₁',
      hoCat_map_homClass_comp_eqToHom _ (hG τ) (hG τ') h₂ h₂',
      hoCat_map_homClass_comp_eqToHom _ (hK τ) (hK τ') h₃ h₃'⟩
  · obtain ⟨v, v₁, v₂, v₃, ⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩, h₃, h₃'⟩ := hb β
    have hx₁ := (TensorCat.objMap_swapMorphism_segalMorphism_zero Φ (t (l β))).trans (hG _)
    have hx₂ := (TensorCat.objMap_swapMorphism_segalMorphism_one Φ (t (l β))).trans (hF _)
    have hx₃ := (TensorCat.objMap_swapMorphism_foldMorphism Φ (t (l β))).trans (hK _)
    refine ⟨homClass v, ?_, ?_, ?_⟩
    · refine (hoCat_map_homClass_comp_eqToHom _ hx₁ (hF _) h₁ h₁').trans ?_
      exact (congrArg (· ≫ _) (eqToHom_trans _ (congrArg hoCat.mk (hG (l β)))).symm).trans
        (Category.assoc _ _ _)
    · refine (hoCat_map_homClass_comp_eqToHom _ hx₂ (hG _) h₂ h₂').trans ?_
      exact (congrArg (· ≫ _) (eqToHom_trans _ (congrArg hoCat.mk (hF (l β)))).symm).trans
        (Category.assoc _ _ _)
    · refine (hoCat_map_homClass_comp_eqToHom _ hx₃ (hK _) h₃ h₃').trans ?_
      exact (congrArg (· ≫ _) (eqToHom_trans _ (congrArg hoCat.mk (hK (l β)))).symm).trans
        (Category.assoc _ _ _)

end Family

end

end BraidedDualizability.BrTensModel.Universe

end
