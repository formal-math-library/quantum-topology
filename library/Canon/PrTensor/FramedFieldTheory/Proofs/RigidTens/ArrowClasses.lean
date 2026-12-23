/-
Arrows as classes of arrows of the first direction.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Points
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Part

/-!
# Arrows as classes of arrows of the first direction

An arrow of the value at `⟨1⟩` has a class among the arrows of its first direction, complete or
not. Maps carry classes to classes of images, every arrow of the first direction between two
objects is such a class, and in a complete value the class is that of the homotopy category.

* `BraidedDualizability.FramedPointing.lineClass`, `lineClass_map`, `exists_lineClass_eq`.
* `BraidedDualizability.FramedPointing.arrow_hoPointsFunctor_map_homMk`.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.HoPoint
  HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.FramedPointing

section Maps

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 1)}

/-- Maps carry the class of an arrow to that of its image. -/
theorem map_zeroSliceMap' (f : X ⟶ Y) {x y : X.Obj} (u : (X.homSpace x y).Obj) :
    HoArrow.map (zeroSliceMap' f)
        (⟨X.objZero x, X.objZero y, SSet.π₀.mk u⟩ : HoArrow X.zeroSlice) =
      ⟨Y.objZero (objMap f x), Y.objZero (objMap f y),
        SSet.π₀.mk (objMap (homSpaceMap f x y) u)⟩ := by
  have hobj : ∀ z : X.Obj, ((zeroSliceMap' f).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero z) =
      Y.objZero (objMap f z) := fun z =>
    congrArg (fun t => t.app (op ⦋0⦌) z)
      (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
  have key : ∀ (x' y' : (Y.zeroSlice _⦋0⦌) _⦋0⦌)
      (_ : ((zeroSliceMap' f).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) = x')
      (_ : ((zeroSliceMap' f).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero y) = y')
      (α : mapSpace X.zeroSlice (X.objZero x) (X.objZero y) ⟶ mapSpace Y.zeroSlice x' y'),
      (∃ h₁ h₂, α = hoPullback.map ((zeroSliceMap' f).app (op ⦋1⦌)) (𝟙 Δ[0])
        (MonoidalCategoryStruct.tensorHom ((zeroSliceMap' f).app (op ⦋0⦌))
          ((zeroSliceMap' f).app (op ⦋0⦌))) h₁ h₂) →
      HoArrow.map (zeroSliceMap' f)
          (⟨X.objZero x, X.objZero y, SSet.π₀.mk u⟩ : HoArrow X.zeroSlice) =
        ⟨x', y', SSet.mapπ₀ α (SSet.π₀.mk u)⟩ := by
    rintro _ _ rfl rfl α ⟨h₁, h₂, rfl⟩
    rfl
  refine key _ _ (hobj x) (hobj y) ((homSpaceMap f x y).app (op (zeroIndex n)))
    ⟨by ext : 1 <;> simp, by ext : 1 <;> simp [SSet.const_comp, hobj], rfl⟩

end Maps

section Lines

variable {X X' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {x y : (X.obj (1 : ℕ)).Obj}

/-- The class of an arrow among the arrows of the first direction. -/
def lineClass (u : ((X.obj (1 : ℕ)).homSpace x y).Obj) : HoArrow (line X (1 : ℕ)) :=
  HoArrow.map (eqToHom (slice_zero_zeroIndex (X.obj (1 : ℕ))).symm)
    (⟨(X.obj (1 : ℕ)).objZero x, (X.obj (1 : ℕ)).objZero y, SSet.π₀.mk u⟩ :
      HoArrow (X.obj (1 : ℕ)).zeroSlice)

/-- The point of an object in the first direction. -/
def linePoint (x : (X.obj (1 : ℕ)).Obj) : ((line X (1 : ℕ)) _⦋0⦌) _⦋0⦌ :=
  ((eqToHom (slice_zero_zeroIndex (X.obj (1 : ℕ))).symm).app (op ⦋0⦌)).app (op ⦋0⦌)
    ((X.obj (1 : ℕ)).objZero x)

/-- Maps carry classes to classes of images. -/
theorem lineClass_map (φ : X ⟶ X') (u : ((X.obj (1 : ℕ)).homSpace x y).Obj) :
    HoArrow.map (lineMap φ (1 : ℕ)) (lineClass u) =
      lineClass (objMap (homSpaceMap (φ.app (1 : ℕ)) x y) u) := by
  have key : ∀ {G G' : SimplexCategoryᵒᵖ ⥤ (Fin 3 → SimplexCategory)ᵒᵖ} (e : G' = G)
      (hP : G ⋙ X.obj (1 : ℕ) = G' ⋙ X.obj (1 : ℕ))
      (hQ : G ⋙ X'.obj (1 : ℕ) = G' ⋙ X'.obj (1 : ℕ)),
      Functor.whiskerLeft G (φ.app (1 : ℕ)) ≫ eqToHom hQ =
        eqToHom hP ≫ Functor.whiskerLeft G' (φ.app (1 : ℕ)) := by
    intro G G' e hP hQ
    subst e
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine (HoArrow.map_map _ _ _).trans (Eq.trans ?_ (congrArg (HoArrow.map _)
    (map_zeroSliceMap' (φ.app (1 : ℕ)) u)))
  refine Eq.trans ?_ (HoArrow.map_map _ _ _).symm
  exact congrArg (fun t => HoArrow.map t _)
    (key (congrArg Functor.op (sliceFunctor_zero_zeroIndex (n := 2))) _ _).symm

/-- Maps carry points of objects to points of images. -/
theorem lineMap_linePoint (φ : X ⟶ X') (x : (X.obj (1 : ℕ)).Obj) :
    ((lineMap φ (1 : ℕ)).app (op ⦋0⦌)).app (op ⦋0⦌) (linePoint x) =
      linePoint (objMap (φ.app (1 : ℕ)) x) :=
  congrArg (·.src) (lineClass_map φ ((X.obj (1 : ℕ)).idHom x))

/-- Every arrow of the first direction between two objects is a class. -/
theorem exists_lineClass_eq (a : HoArrow (line X (1 : ℕ))) (hs : a.src = linePoint x)
    (ht : a.tgt = linePoint y) :
    ∃ u : ((X.obj (1 : ℕ)).homSpace x y).Obj, lineClass u = a := by
  have key : ∀ {Z Z' : SimplicialObject SSet.{v}} (e : Z = Z') {p q : (Z _⦋0⦌) _⦋0⦌}
      (a : HoArrow Z'), a.src = ((eqToHom e).app (op ⦋0⦌)).app (op ⦋0⦌) p →
      a.tgt = ((eqToHom e).app (op ⦋0⦌)).app (op ⦋0⦌) q →
      ∃ k : SSet.π₀ (mapSpace Z p q), HoArrow.map (eqToHom e) (⟨p, q, k⟩ : HoArrow Z) = a := by
    rintro Z _ rfl p q ⟨p', q', k⟩ hp hq
    change p' = p at hp
    change q' = q at hq
    subst hp hq
    exact ⟨k, HoPoint.map_id_arrow_eq _⟩
  obtain ⟨k, hk⟩ := key (slice_zero_zeroIndex (X.obj (1 : ℕ))).symm a hs ht
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective k
  exact ⟨u, hk⟩

end Lines

section Complete

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (hT : IsSymmetricMonoidalComplete T)
  {x y : (T.obj (1 : ℕ)).Obj}

/-- In a complete value the class of an arrow is that of the homotopy category. -/
theorem arrow_hoPointsFunctor_map_homMk (c : ((T.obj (1 : ℕ)).homSpace x y).Obj) :
    arrow ((hoPointsFunctor hT 1).map (hoCat.homMk c)) = lineClass c :=
  (arrow_map _ _).trans
    (congrArg (HoArrow.map _) (congrArg arrow (toPoints_map_homMk (hT.2 (1 : ℕ)) c)))

end Complete

end BraidedDualizability.FramedPointing

end
