import Canon.PrTensor.Presentation.Proofs.Model4.Colour.IconExtension
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.SingleColour
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringEdge
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringInvertible
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.RestrictLemmas

/-!
# Morphisms of strings of grids on several colours

Morphisms of strings of length one of Morita grids with given vertices are families of morphisms of
their restrictions to the single colours: the icon at the edge is known there and may be prescribed
there.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.restrictStrings_proj_bijective`
* `BraidedDualizability.BrTensModel.GridCondition.tuple_hom_bijective_atSecond`: the Segal
  condition on morphisms for several colours.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

namespace PlaneHom

variable {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q} {F G : PlaneHom A B}

/-- The component of a restricted icon. -/
theorem cellApp_restrict {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P) (e : Q' →o Q)
    (η : F ⟶ G) {p q : Q'} (g : p ≤ q) {i j : P'} (h : i ≤ j)
    (X : A.Cell (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g)) :
    Icon.cellApp ((restrictFunctor f e).map η) g h X =
      Icon.cellApp η (e.monotone g) (f.monotone h) X := rfl

/-- Restriction along the identities is faithful on icons. -/
theorem restrictFunctor_id_injective :
    Function.Injective ((restrictFunctor OrderHom.id OrderHom.id).map : (F ⟶ G) → _) :=
  fun η θ h ↦ hom_ext_cell fun g _ _ hij X ↦
    (cellApp_restrict OrderHom.id OrderHom.id η g hij X).symm.trans
      ((congrArg (fun ζ ↦ Icon.cellApp ζ g hij X) h).trans
        (cellApp_restrict OrderHom.id OrderHom.id θ g hij X))

/-- Restriction along the identities is full on icons, keeping invertibility on degenerate
boxes. -/
theorem exists_restrictFunctor_id_map_eq
    (η : (restrictFunctor OrderHom.id OrderHom.id).obj F ⟶
      (restrictFunctor OrderHom.id OrderHom.id).obj G) :
    ∃ θ : F ⟶ G, (restrictFunctor OrderHom.id OrderHom.id).map θ = η ∧
      (IsIsoDiag η → IsIsoDiag θ) :=
  ⟨{ app := fun p q g ↦
      { app := fun i j h ↦ (η.app p q g).app i j h
        μ_comm := fun h h' X Y ↦ (η.app p q g).μ_comm h h' X Y
        ε_comm := fun i ↦ (η.app p q g).ε_comm i }
     vμ_comm := fun g g' _ _ h X Y ↦ η.vμ_comm g g' h X Y
     vε_comm := fun p _ _ h ↦ η.vε_comm p h },
    hom_ext_cell fun _ _ _ _ _ ↦ rfl,
    fun h ↦ { row := fun g i X ↦ h.row g i X, col := fun p _ _ g X ↦ h.col p g X }⟩

end PlaneHom

namespace GridHom

variable {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q] {L L' : GridData k m P Q}
  {F G : GridHom L L'} {φ : Fin m → ColourMap m' m} {S₀ : Fin m' → Bool}

/-- An icon is known by its restrictions along maps of colours whose images of one colour are the
single colours. -/
theorem icon_ext_pullbacks (hs : IsSingleColour fun a ↦ (φ a).toFun S₀) (hL : L.IsMorita)
    {θ θ' : F ⟶ G}
    (w : ∀ a, ((pullbackFunctor (φ a) OrderHom.id OrderHom.id).map θ).app S₀ =
      ((pullbackFunctor (φ a) OrderHom.id OrderHom.id).map θ').app S₀) : θ = θ' :=
  icon_ext_single hs hL fun a ↦ PlaneHom.restrictFunctor_id_injective (w a)

/-- Icons of the restrictions along such maps of colours are those of one icon at that colour. -/
theorem exists_icon_pullbacks (hs : IsSingleColour fun a ↦ (φ a).toFun S₀) (hL : L.IsMorita)
    (η : ∀ a, F.pullback (φ a) OrderHom.id OrderHom.id ⟶
      G.pullback (φ a) OrderHom.id OrderHom.id) (hη : ∀ a, IsIsoDiag (η a)) :
    ∃ θ : F ⟶ G, IsIsoDiag θ ∧
      ∀ a, ((pullbackFunctor (φ a) OrderHom.id OrderHom.id).map θ).app S₀ = (η a).app S₀ := by
  choose c hc hd using fun a ↦ PlaneHom.exists_restrictFunctor_id_map_eq
    (F := F.hom ((φ a).toFun S₀)) (G := G.hom ((φ a).toFun S₀)) ((η a).app S₀)
  obtain ⟨θ, hθ⟩ := exists_icon_single hs hL c
  exact ⟨θ, isIsoDiag_of_single hs hL θ fun a ↦ (hθ a).symm ▸ hd a (hη a S₀),
    fun a ↦ (congrArg (PlaneHom.restrictFunctor OrderHom.id OrderHom.id).map (hθ a)).trans
      (hc a)⟩

end GridHom

namespace GridCondition

variable {C : GridCondition k} {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

/-- Morphisms of strings of length `1` between Morita grids on finitely many points are families of
morphisms of their restrictions to the points. -/
theorem restrictStrings_proj_bijective {V : Fin 2 → C.Obj m P Q} (hV : (V 0).1.IsMorita)
    (x y : C.StringsWith V) :
    Function.Bijective fun (u : (⟨V, x⟩ : C.StringCat m P Q (Fin 2)) ⟶ ⟨V, y⟩) (i : Fin m) ↦
      (restrictStrings (C := C) (colourMap (SegalGamma.proj m i)) OrderHom.id OrderHom.id
        OrderHom.id).map u := by
  have hs := isSingleColour_colourMap_proj m
  refine ⟨fun u v h ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨η, rfl⟩ := (C.stringIncl V).map_surjective u
    obtain ⟨θ, rfl⟩ := (C.stringIncl V).map_surjective v
    refine congrArg _ (GridString.hom_ext_edge (GridHom.icon_ext_pullbacks hs hV fun i ↦ ?_))
    have e := (C.stringIncl fun β ↦ (V β).pullback (colourMap (SegalGamma.proj m i))
      OrderHom.id OrderHom.id).map_injective (congrFun h i)
    exact congrArg (fun ζ ↦
      (GridString.Icon.app ζ (Fin.zero_le (1 : Fin 2))).app (fun _ ↦ true)) e
  · choose η hη using fun i ↦ (C.stringIncl fun β ↦
      (V β).pullback (colourMap (SegalGamma.proj m i)) OrderHom.id OrderHom.id).map_surjective (w i)
    obtain ⟨c, hiso, hc⟩ := GridHom.exists_icon_pullbacks hs hV
      (F := x.map (Fin.zero_le (1 : Fin 2))) (G := y.map (Fin.zero_le (1 : Fin 2)))
      (fun i ↦ (η i).app (Fin.zero_le (1 : Fin 2)))
      fun i ↦ (η i).isIso_diag (Fin.zero_le (1 : Fin 2))
    obtain ⟨ξ, hξ⟩ := GridString.exists_hom_edge c hiso
    refine ⟨(C.stringIncl V).map ξ, funext fun i ↦
      (congrArg ((C.stringIncl _).map) (GridString.hom_ext_edge ?_)).trans (hη i)⟩
    refine GridHom.icon_ext_single (single := fun (_ : Fin 1) (_ : Fin 1) ↦ true)
      (fun b x ↦ iff_of_true rfl (Subsingleton.elim x b))
      (hV.pullback (colourMap (SegalGamma.proj m i)) OrderHom.id OrderHom.id) fun _ ↦ ?_
    exact (congrArg (fun ζ ↦ ((GridHom.pullbackFunctor (colourMap (SegalGamma.proj m i))
      OrderHom.id OrderHom.id).map ζ).app fun _ ↦ true) hξ).trans (hc i)

/-- Strings of length `1` whose ends are isomorphic have the same vertices. -/
theorem fst_eq_of_sameEnds {f g : C.StringCat m P Q (Fin 2)}
    (h : ∀ i : Fin 2, Nonempty
      ((restrictVertices (C := C) (SimplexCategory.δ i).toOrderHom).obj f ≅
        (restrictVertices (C := C) (SimplexCategory.δ i).toOrderHom).obj g)) : f.1 = g.1 :=
  funext fun β ↦ by
    fin_cases β
    · exact congrFun (fst_eq (h 1).some.hom) 0
    · exact congrFun (fst_eq (h 0).some.hom) 0

/-- With the second index fixed and a condition implying the Morita one, morphisms of strings of
length `1` on finitely many points are families of those on each. -/
theorem tuple_hom_bijective_atSecond
    (hC : ∀ {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q] {L : GridData k m P Q},
      C.holds L → L.IsMorita)
    (q : SimplexCategory) {a : ℕ} {f g : (C.stringDiagram.atSecond q).cat m a 1}
    (h : (C.stringDiagram.atSecond q).SameEnds f g) :
    Function.Bijective fun (u : f ⟶ g) (i : Fin m) ↦
      ((C.stringDiagram.atSecond q).restrPoint i a 1).map u := by
  simp only [Universe.TensorMoritaDiagram.SameEnds, restrB_atSecond] at h
  obtain ⟨V, x⟩ := f
  obtain ⟨W, y⟩ := g
  obtain rfl : V = W := fst_eq_of_sameEnds h
  exact restrictStrings_proj_bijective (hC (V 0).2) x y

end GridCondition

end BraidedDualizability.BrTensModel

end
