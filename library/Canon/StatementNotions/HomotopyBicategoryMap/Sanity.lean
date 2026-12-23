import Canon.CobordismLurie.HomotopyBicategory.Sanity
import Canon.HigherCat.Extension
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.StatementNotions.HomotopyBicategory.DoubleNerveMap
import Canon.StatementNotions.HomotopyBicategoryMap

/-!
# Tests of the pseudofunctor of homotopy 2-categories

On the categories of 1-morphisms it is the functor of homotopy categories of the map of mapping
objects; identities and composites of maps give identities and composites, and weak equivalences
give equivalences. The comparison of composites is determined by the 2-simplices. The map of nerves
of a functor gives back the functor, and the map of double nerves of a monotone homomorphism gives
back the homomorphism.
-/

namespace StatementNotions.HomotopyBicategoryMapTests

universe u

open CategoryTheory CategoryTheory.Prod Bicategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace CobordismLurie LabelledSimplex IsSegalDiagram

/-- A levelwise weak homotopy equivalence of spaces with Kan levels induces an equivalence of
homotopy categories. -/
theorem isEquivalence_firstHoCatMap {n : ℕ} {A B : NUpleSimplicialSpace.{u} (n + 1)}
    {hA : IsSegalSpace A.zeroSlice} {hB : IsSegalSpace B.zeroSlice} (ψ : A ⟶ B)
    (kA : ∀ k, SSet.KanComplex (A.obj k)) (kB : ∀ k, SSet.KanComplex (B.obj k))
    (hψ : ∀ k, IsWeakEquivalence (ψ.app k)) :
    (FirstHoCat.map (h := hA) (h' := hB) ψ).IsEquivalence := by
  have hbij : ∀ p q : A.Obj, Function.Bijective (SSet.mapπ₀ (FirstHoCat.arrowMap ψ p q)) :=
    fun p q => (isWeakEquivalence_homSpaceMapOfEq_app ψ rfl rfl kA kB hψ _).bijective_mapπ₀
  refine { faithful := ⟨fun {p q} _ _ h => (hbij p.obj q.obj).1 h⟩,
           full := ⟨fun {p q} u => (hbij p.obj q.obj).2 u⟩, essSurj := ⟨fun y => ?_⟩ }
  obtain ⟨c, hc⟩ := (hψ (op (zeroIndex (n + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk y.obj)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  have := kB (op (zeroIndex (n + 1)))
  exact ⟨⟨x⟩, FirstHoCat.nonempty_iso_of_π₀_eq ((SSet.mapπ₀_mk _ _).symm.trans hc)⟩

section General

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
  {hY : IsNFoldSegal Y} {hZ : IsNFoldSegal Z} (φ : X ⟶ Y) (ψ : Y ⟶ Z)

/-- On objects the pseudofunctor is the map, and on the category of 1-morphisms between two
objects it is the functor of homotopy categories of the map of mapping objects. -/
theorem obj_eq_and_mapFunctor_eq (a b : HomotopyBicategory X hX) :
    ((homotopyBicategoryMap (hY := hY) φ).obj a).obj = objMap φ a.obj ∧
      (homotopyBicategoryMap (hY := hY) φ).mapFunctor a b =
        (FirstHoCat.map (homSpaceMap φ a.obj b.obj) :
          FirstHoCat _ (isSegalSpace_zeroSlice (hX.homSpace a.obj b.obj)) ⥤
            FirstHoCat _ (isSegalSpace_zeroSlice
              (hY.homSpace (objMap φ a.obj) (objMap φ b.obj)))) :=
  ⟨rfl, rfl⟩

/-- The identity induces the identity functors on the categories of 1-morphisms. -/
theorem mapFunctor_id (a b : HomotopyBicategory X hX) :
    (homotopyBicategoryMap (hY := hX) (𝟙 X)).mapFunctor a b = 𝟭 _ :=
  (congrArg (fun q => FirstHoCat.map q) (simplexSpaceMap_id ![a.obj, b.obj])).trans
    FirstHoCat.map_id

/-- A composite of maps induces the composite functors on the categories of 1-morphisms. -/
theorem mapFunctor_comp (a b : HomotopyBicategory X hX) :
    (homotopyBicategoryMap (hY := hZ) (φ ≫ ψ)).mapFunctor a b =
      (homotopyBicategoryMap (hY := hY) φ).mapFunctor a b ⋙
        (homotopyBicategoryMap (hY := hZ) ψ).mapFunctor _ _ :=
  (congrArg (fun q => FirstHoCat.map q) (simplexSpaceMap_comp φ ψ
    (DiagramMap.image_pair (objMap φ) a.obj b.obj) (DiagramMap.image_pair (objMap ψ) _ _)
    (DiagramMap.image_pair (objMap (φ ≫ ψ)) a.obj b.obj))).trans (FirstHoCat.map_comp _ _)

/-- A levelwise weak homotopy equivalence induces equivalences of the categories of 1-morphisms. -/
theorem isEquivalence_mapFunctor (hφ : ∀ k, IsWeakEquivalence (φ.app k))
    (a b : HomotopyBicategory X hX) :
    ((homotopyBicategoryMap (hY := hY) φ).mapFunctor a b).IsEquivalence :=
  isEquivalence_firstHoCatMap (homSpaceMap φ a.obj b.obj)
    (fun k => kanComplex_simplexSpace hX ![a.obj, b.obj] k)
    (fun k => kanComplex_simplexSpace hY ![objMap φ a.obj, objMap φ b.obj] k)
    fun K => isWeakEquivalence_homSpaceMapOfEq_app φ rfl rfl (fun k => hX.1.kanComplex_obj 0 k.unop)
      (fun k => hY.1.kanComplex_obj 0 k.unop) hφ K

/-- Identities go to identities. -/
theorem map_id (a : HomotopyBicategory X hX) :
    ∃ h : (homotopyBicategoryMap (hY := hY) φ).map (𝟙 a) = 𝟙 _,
      (homotopyBicategoryMap (hY := hY) φ).mapId a = eqToIso h :=
  ⟨_, rfl⟩

/-- Some 2-simplex has edges isomorphic to any two composable 1-morphisms, and the comparison of
composites is the one 2-morphism that carries its folding to the folding of its image. -/
theorem mapComp_characterised {a b c : HomotopyBicategory X hX} (f : a ⟶ b) (g : b ⟶ c) :
    let F := homotopyBicategoryMap (hX := hX) (hY := hY) φ
    let θ := simplexDiagramMap φ hX hY
    let h := DiagramMap.image_triple (objMap φ) a.obj b.obj c.obj
    ∃ (W : level (simplexDiagram hX).toFunctor (triple a.obj b.obj c.obj))
      (i : f ≅ (show a ⟶ b from (pr _ (edge₀₁ a.obj b.obj c.obj)).obj W))
      (j : g ≅ (show b ⟶ c from (pr _ (edge₁₂ a.obj b.obj c.obj)).obj W)),
      ∀ κ : F.map f ≫ F.map g ⟶ F.map (f ≫ g),
        κ ≫ F.map₂ ((isSegalDiagram_simplexDiagram hX).fold (DiagramMap.selfTriangle _ _ _) i.hom
              j.hom) ≫ (θ.edgeIso h (edge₀₂ _ _ _) (edge₀₂ _ _ _) rfl W).hom =
          (isSegalDiagram_simplexDiagram hY).fold (DiagramMap.selfTriangle _ _ _)
            (F.map₂ i.hom ≫ (θ.edgeIso h (edge₀₁ _ _ _) (edge₀₁ _ _ _) rfl W).hom)
            (F.map₂ j.hom ≫ (θ.edgeIso h (edge₁₂ _ _ _) (edge₁₂ _ _ _) rfl W).hom) ↔
        κ = (F.mapComp f g).inv := by
  intro F θ h
  have hP := isSegalDiagram_simplexDiagram hX
  have hQ := isSegalDiagram_simplexDiagram hY
  obtain ⟨W, i, j, -⟩ := θ.exists_compIso_fold hP hQ f g
  have key := θ.compIso_fold h hP hQ (DiagramMap.selfTriangle a.obj b.obj c.obj)
    (DiagramMap.selfTriangle _ _ _) rfl rfl rfl i.hom j.hom
  have : IsIso (hP.fold (DiagramMap.selfTriangle a.obj b.obj c.obj) i.hom j.hom) := inferInstance
  refine ⟨W, i, j, fun κ => ⟨fun e => ?_, fun e => e ▸ key⟩⟩
  exact (cancel_mono ((θ.edge a.obj c.obj).map (hP.fold (DiagramMap.selfTriangle _ _ _) i.hom
    j.hom) ≫ (θ.edgeIso h (edge₀₂ _ _ _) (edge₀₂ _ _ _) rfl W).hom)).1 (e.trans key.symm)

end General

section CategoryNerve

open IsSegalDiagram.SpaceTests

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (G : C ⥤ D)

/-- The map of nerves of a functor, in the first of two directions. -/
abbrev nerveTwoMap : nerveTwo C ⟶ nerveTwo D :=
  (extensionFunctor 1).map (discreteSpace.map (nerveMap G))

/-- The morphism of the image of an edge of a nerve is the image of its morphism. -/
theorem homEquiv_map_nerveMap {x y : (nerve C) _⦋0⦌} (e : (nerve C).Edge x y) :
    nerve.homEquiv (e.map (nerveMap G)) = G.map (nerve.homEquiv e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  exact (nerve.homEquiv_edgeMk_map_nerveMap f G).trans
    (congrArg G.map (nerve.homEquiv_edgeMk f)).symm

/-- The homotopy 2-categories of nerves are the categories, and the pseudofunctor of the map of
nerves of a functor is the functor. -/
theorem nerve_map {hX : IsNFoldSegal (nerveTwo C)} {hY : IsNFoldSegal (nerveTwo D)}
    {a b : HomotopyBicategory (n := 0) (nerveTwo C) hX} (f : a ⟶ b) :
    nerveMorphism (hX := hY)
        ((homotopyBicategoryMap (n := 0) (hY := hY) (nerveTwoMap G)).map f) =
      G.map (nerveMorphism (hX := hX) f) := by
  refine Eq.trans (congrArg nerve.homEquiv (SSet.Edge.ext ((nerveEdgeEquiv_edge _).trans ?_)))
    (homEquiv_map_nerveMap G (nerveEdgeEquiv (hX := hX) f))
  have h : simplexSpaceMap (nerveTwoMap G) (DiagramMap.image_pair _ a.obj b.obj) ≫
      hoPullbackFunctor.fst _ _ =
        hoPullbackFunctor.fst _ _ ≫ (curryMap (nerveTwoMap G)).app (op ⦋1⦌) :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  exact congrArg (fun ψ => objMap ψ (FirstHoCat.obj f)) h

end CategoryNerve

/-- The 1-morphisms of a double nerve are the elements of the monoid, and the pseudofunctor of a
monotone homomorphism is that homomorphism on them. -/
theorem nerveElement_map {M N : Type u} [CommMonoid M] [Preorder M] [CommMonoid N] [Preorder N]
    (h : M →* N) (hh : Monotone h) {hX : IsNFoldSegal (doubleNerveSpace M)}
    {hY : IsNFoldSegal (doubleNerveSpace N)} {a b : HomotopyBicategory (doubleNerveSpace M) hX}
    (f : a ⟶ b) :
    nerveElement (M := N) (HomotopyBicategory.Hom.arrow
      ((homotopyBicategoryMap (hY := hY) (doubleNerveMap h hh)).map f)) =
        h (nerveElement (HomotopyBicategory.Hom.arrow f)) := by
  have k : simplexSpaceMap (doubleNerveMap h hh) (DiagramMap.image_pair _ a.obj b.obj) ≫
      hoPullbackFunctor.fst _ _ =
        hoPullbackFunctor.fst _ _ ≫ (curryMap (doubleNerveMap h hh)).app (op ⦋1⦌) :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  exact congrArg (fun ψ => ((show Fin 1 →o MonoidChain N 1 from
    objMap ψ (FirstHoCat.obj f)) 0).1 0 1) k

end StatementNotions.HomotopyBicategoryMapTests
