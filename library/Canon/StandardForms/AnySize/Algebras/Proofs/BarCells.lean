import Canon.CobordismGeneral.Algebras.Proofs.AdjunctionCell
import Canon.StandardForms.AnySize.Algebras.Proofs.BarColumns
import Canon.CobordismGeneral.Algebras.Proofs.FramedEdges
import Canon.StandardForms.AnySize.Algebras.Proofs.SegalCategories
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows

/-!
# Adjunction cells in the bar construction of a nerve from framed edges

For a functor `G` from Segal's category to simplicial categories an adjunction in the bar
construction of its nerve is given by an object `W` over `⟨4⟩`, an isomorphism `φ` of two of its
triangles and four framed edges over `⟨2⟩` whose sides are identities, copies of one unit and of
one counit, and whose composite long sides are the two sides of `φ`.

## Main results

* `StandardForms.AnySize.Algebras.isAdjunctionCell_barColumns`
* `StandardForms.AnySize.Algebras.isAdjointPair_barColumns`
* `StandardForms.AnySize.Algebras.admitsAdjoints_of_forall_barColumns`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable (G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u, u})

/-- The categories of objects of the rows of the bar construction. -/
abbrev barObjects : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} :=
  SegalGamma.ofSimplex ⋙ G ⋙ (evaluation _ _).obj (op ⦋0⦌)

/-- The map of simplicial categories of an operator of the bar construction. -/
abbrev barMap {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) : G.obj (a : ℕ) ⟶ G.obj (b : ℕ) :=
  G.map (SegalGamma.ofSimplex.map θ.op)

/-- Every level of every row has liftings along vertices. -/
abbrev LiftsAllVertices : Prop :=
  ∀ (m : ℕ) (p : ℕ), LiftsVertices (G.obj m) p

variable {G}

/-- The arrow of an identification of equal objects is an identity. -/
theorem arrow_const_eqToIso {S : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (hS : LiftsVertices S 1)
    {a b : S.obj (op ⦋0⦌)} (h : a = b) :
    (FramedEdge.const (eqToIso h)).arrow hS = HoArrow.id (X := column S) (isoNervePoint b) := by
  subst h
  exact FramedEdge.arrow_const_refl hS

/-- An identity before an arrow does not change it. -/
theorem isComposite_id_arrow {S : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (hS : LiftsVertices S 1)
    (hS₂ : LiftsVertices S 2) {a b : S.obj (op ⦋0⦌)} (E : FramedEdge S a b) :
    HoArrow.IsComposite (HoArrow.id (X := column S) (isoNervePoint a)) (E.arrow hS)
      (E.arrow hS) := by
  have h := FramedEdge.isComposite_const_left hS (E := E) hS₂ (Iso.refl a)
  rw [FramedEdge.arrow_const_refl] at h
  rwa [FramedEdge.arrow_eq_of_rel hS (E := E.reframe _ _) (E' := E)
    ⟨Iso.refl _, by simp, by simp⟩] at h

/-- The inverse of an isomorphism before an arrow moves its source along the isomorphism. -/
theorem isComposite_const_inv_left {S : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (hS : LiftsVertices S 1)
    (hS₂ : LiftsVertices S 2) {a a' x b : S.obj (op ⦋0⦌)} (ψ : a ≅ a') (E : FramedEdge S x b)
    (h : x = a) :
    HoArrow.IsComposite ((FramedEdge.const ψ.symm).arrow hS) (E.arrow hS)
      ((E.reframe (eqToIso h ≪≫ ψ) (Iso.refl b)).arrow hS) := by
  subst h
  have h' := FramedEdge.isComposite_const_left hS (E := E) hS₂ ψ.symm
  rwa [FramedEdge.arrow_eq_of_rel hS (E := E.reframe ψ.symm.symm (Iso.refl b))
    (E' := E.reframe (eqToIso rfl ≪≫ ψ) (Iso.refl b))
    ⟨Iso.refl _, by simp, by simp⟩] at h'

/-- Operators act on the points of rows by restriction. -/
theorem barColumns_map_point {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) (W : (barObjects G).obj (op ⦋a⦌)) :
    (((barColumns G).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) (isoNervePoint W) =
      isoNervePoint ((chainPull (barObjects G) θ).obj W) :=
  isoNerveMap_app_isoNervePoint _ W

variable (hL : LiftsAllVertices G)

/-- Operators act on the arrows of framed edges through their images. -/
theorem barColumns_map_arrow {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) {x y : (G.obj (a : ℕ)).obj (op ⦋0⦌)}
    (E : FramedEdge (G.obj (a : ℕ)) x y) :
    HoArrow.map ((barColumns G).map θ.op) (E.arrow (hL a 1)) =
      (E.map (barMap G θ)).arrow (hL b 1) :=
  FramedEdge.map_arrow (hL a 1) (barMap G θ) (hL b 1) E

variable (hG : IsSegalCategories G)

include hG in
/-- Over `⟨0⟩` parallel maps of objects are equal. -/
theorem hom_eq_of_zero {x y : (G.obj (0 : ℕ)).obj (op ⦋0⦌)} (f g : x ⟶ y) : f = g :=
  haveI := hG.singletons 0 (op ⦋0⦌)
  (Functor.pi' fun β : Fin 0 =>
    ((G.map (SegalGamma.segalMorphism 0 β)).app (op ⦋0⦌)).toFunctor).map_injective
      (funext fun β => β.elim0)

/-- Operators act on degenerate edges of isomorphisms through their images. -/
theorem barColumns_map_const {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) {x y : (barObjects G).obj (op ⦋a⦌)}
    (ψ : x ≅ y) :
    HoArrow.map ((barColumns G).map θ.op)
        ((FramedEdge.const (S := G.obj (a : ℕ)) ψ).arrow (hL a 1)) =
      (FramedEdge.const (S := G.obj (b : ℕ))
        ((chainPull (barObjects G) θ).mapIso ψ)).arrow (hL b 1) :=
  (barColumns_map_arrow hL θ _).trans (FramedEdge.arrow_eq_of_rel _ (FramedEdge.map_const _ ψ))

include hG in
/-- An isomorphism of the ends read over `⟨0⟩` gives an identity when its ends agree there. -/
theorem barColumns_map_const_zero {x y : (barObjects G).obj (op ⦋1⦌)} (ψ : x ≅ y)
    (p : (chainPull (barObjects G) (SimplexCategory.δ (1 : Fin 2))).obj x =
      (chainPull (barObjects G) (SimplexCategory.δ (1 : Fin 2))).obj y) :
    HoArrow.map ((barColumns G).σ 0) (HoArrow.map ((barColumns G).δ (1 : Fin 2))
        ((FramedEdge.const (S := G.obj (1 : ℕ)) ψ).arrow (hL 1 1))) =
      HoArrow.id (X := column (G.obj (1 : ℕ)))
        (isoNervePoint ((chainPull (barObjects G) (SimplexCategory.σ (0 : Fin 1))).obj
          ((chainPull (barObjects G) (SimplexCategory.δ (1 : Fin 2))).obj y))) := by
  refine ((congrArg (HoArrow.map ((barColumns G).σ 0))
    (barColumns_map_const hL (SimplexCategory.δ (1 : Fin 2)) ψ)).trans
      (barColumns_map_const hL (SimplexCategory.σ (0 : Fin 1)) _)).trans ?_
  rw [show (chainPull (barObjects G) (SimplexCategory.δ (1 : Fin 2))).mapIso ψ = eqToIso p from
    Iso.ext (hom_eq_of_zero hG _ _), eqToIso_map]
  exact arrow_const_eqToIso _ _

variable {W : (barObjects G).obj (op ⦋4⦌)}

variable (W) in
/-- The face of the cell on three of its vertices. -/
private abbrev tri (a b c : Fin 5) := chainTriangle (barObjects G) W a b c

variable (W) in
/-- The edge of the cell on two of its vertices. -/
private abbrev ed (a b : Fin 5) := chainEdge (barObjects G) W a b

/-- The `i`-th coface of the triangle. -/
private abbrev d (i : Fin 3) := SimplexCategory.δ (n := 1) i

include hG in
/-- **The adjunction cell of framed edges.** -/
theorem isAdjunctionCell_barColumns (φ : tri W 0 1 2 ≅ tri W 2 3 4)
    (A : FramedEdge (G.obj (2 : ℕ)) (tri W 3 3 4) (tri W 1 3 4))
    (B : FramedEdge (G.obj (2 : ℕ)) (tri W 1 2 4) (tri W 1 2 2))
    (C : FramedEdge (G.obj (2 : ℕ)) (tri W 0 1 1) (tri W 0 1 3))
    (D : FramedEdge (G.obj (2 : ℕ)) (tri W 0 2 3) (tri W 2 2 3))
    (hA : (A.map (barMap G (d 0))).arrow (hL 1 1) =
      HoArrow.id (X := column (G.obj (1 : ℕ))) (isoNervePoint (ed W 3 4)))
    (hB : (B.map (barMap G (d 2))).arrow (hL 1 1) =
      HoArrow.id (X := column (G.obj (1 : ℕ))) (isoNervePoint (ed W 1 2)))
    (hC : (C.map (barMap G (d 2))).arrow (hL 1 1) =
      HoArrow.id (X := column (G.obj (1 : ℕ))) (isoNervePoint (ed W 0 1)))
    (hD : (D.map (barMap G (d 0))).arrow (hL 1 1) =
      HoArrow.id (X := column (G.obj (1 : ℕ))) (isoNervePoint (ed W 2 3)))
    (hunit : (A.map (barMap G (d 2))).arrow (hL 1 1) =
      (C.map (barMap G (d 0))).arrow (hL 1 1))
    (hcounit : (B.map (barMap G (d 0))).arrow (hL 1 1) =
      ((D.map (barMap G (d 2))).reframe
        (eqToIso (face_eq_face (barObjects G) W 2 1 0 2 3 0 1 2 (by decide)) ≪≫
          (chainPull (barObjects G) (d 1)).mapIso φ) (Iso.refl _)).arrow (hL 1 1))
    (hleft : HoArrow.IsComposite ((A.map (barMap G (d 1))).arrow (hL 1 1))
      ((B.map (barMap G (d 1))).arrow (hL 1 1))
      ((FramedEdge.const ((chainPull (barObjects G) (d 0)).mapIso φ).symm).arrow (hL 1 1)))
    (hright : HoArrow.IsComposite ((C.map (barMap G (d 1))).arrow (hL 1 1))
      ((D.map (barMap G (d 1))).arrow (hL 1 1))
      ((FramedEdge.const ((chainPull (barObjects G) (d 2)).mapIso φ)).arrow (hL 1 1))) :
    AdmitsAdjoints.IsAdjunctionCell (barColumns G) (isoNervePoint W) := by
  have hedge : ∀ a b : Fin 5, edgeOf (barColumns G) (isoNervePoint W) a b =
      isoNervePoint (ed W a b) := fun a b => barColumns_map_point _ W
  have htri : ∀ a b c : Fin 5, triangleOf (barColumns G) (isoNervePoint W) a b c =
      isoNervePoint (tri W a b c) := fun a b c => barColumns_map_point _ W
  have hface : ∀ (i : Fin 3) {x y : (G.obj (2 : ℕ)).obj (op ⦋0⦌)}
      (E : FramedEdge (G.obj (2 : ℕ)) x y),
      HoArrow.map ((barColumns G).δ i) (E.arrow (hL 2 1)) =
        (E.map (barMap G (SimplexCategory.δ i))).arrow (hL 1 1) :=
    fun i _ _ E => barColumns_map_arrow hL _ E
  let T := (FramedEdge.const φ).arrow (hL 2 1)
  let T' := (FramedEdge.const φ.symm).arrow (hL 2 1)
  have hT : ∀ (i : Fin 3) {x y : (G.obj (2 : ℕ)).obj (op ⦋0⦌)} (ψ : x ≅ y),
      HoArrow.map ((barColumns G).δ i) ((FramedEdge.const ψ).arrow (hL 2 1)) =
        (FramedEdge.const ((chainPull (barObjects G) (SimplexCategory.δ i)).mapIso ψ)).arrow
          (hL 1 1) :=
    fun i _ _ ψ => barColumns_map_const hL _ ψ
  refine (unitCounitCell_iff_adjunctionArrows (Y := barColumns G) (isoNervePoint W)).2
    ⟨A.arrow (hL 2 1), B.arrow (hL 2 1), C.arrow (hL 2 1), D.arrow (hL 2 1), T, T', ?_⟩
  refine ⟨(FramedEdge.src_arrow _ _).trans (htri 3 3 4).symm,
    (FramedEdge.tgt_arrow _ _).trans (htri 1 3 4).symm,
    (FramedEdge.src_arrow _ _).trans (htri 1 2 4).symm,
    (FramedEdge.tgt_arrow _ _).trans (htri 1 2 2).symm,
    (FramedEdge.src_arrow _ _).trans (htri 0 1 1).symm,
    (FramedEdge.tgt_arrow _ _).trans (htri 0 1 3).symm,
    (FramedEdge.src_arrow _ _).trans (htri 0 2 3).symm,
    (FramedEdge.tgt_arrow _ _).trans (htri 2 2 3).symm,
    (FramedEdge.src_arrow _ _).trans (htri 0 1 2).symm,
    (FramedEdge.tgt_arrow _ _).trans (htri 2 3 4).symm, ?_, ?_,
    (hface 0 A).trans (hA.trans (congrArg HoArrow.id (hedge 3 4).symm)),
    (hface 2 B).trans (hB.trans (congrArg HoArrow.id (hedge 1 2).symm)),
    (hface 2 C).trans (hC.trans (congrArg HoArrow.id (hedge 0 1).symm)),
    (hface 0 D).trans (hD.trans (congrArg HoArrow.id (hedge 2 3).symm)), ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun x => HoArrow.IsComposite T T' (HoArrow.id x))
      (FramedEdge.src_arrow _ _)).mpr (FramedEdge.isComposite_const_symm _ (hL 2 2) φ)
  · exact (congrArg (fun x => HoArrow.IsComposite T' T (HoArrow.id x))
      (FramedEdge.tgt_arrow _ _)).mpr (FramedEdge.isComposite_const_symm _ (hL 2 2) φ.symm)
  · rw [hface 0 C, hface 2 A, hunit]
    have p : (chainPull (barObjects G) (SimplexCategory.δ (1 : Fin 2))).obj
          ((chainPull (barObjects G) (d 0)).obj (tri W 2 3 4)) =
        (chainPull (barObjects G) (SimplexCategory.δ (1 : Fin 2))).obj
          ((chainPull (barObjects G) (d 0)).obj (tri W 0 1 2)) := by
      rw [chainPull_obj_obj, chainPull_obj_obj, chainPull_obj_obj, chainPull_obj_obj]
      exact congrArg (fun g => ((G.map g).app (op ⦋0⦌)).toFunctor.obj W)
        (SegalGamma.hom_ext (by decide))
    have h₀ := (congrArg (fun u => HoArrow.map ((barColumns G).σ 0)
      (HoArrow.map ((barColumns G).δ (1 : Fin 2)) u)) (hT 0 φ.symm)).trans
        (barColumns_map_const_zero hL hG _ p)
    have q := degenerate_eq_face (barObjects G) W 0 1 2 0 0 1 1 (by decide)
    replace h₀ := h₀.trans (congrArg (fun x => HoArrow.id (X := column (G.obj (1 : ℕ)))
      (isoNervePoint x)) q)
    exact (congrArg (fun u => HoArrow.IsComposite u _ _) h₀).mpr
      (isComposite_id_arrow _ (hL 1 2) _)
  · erw [hface 2 D, hface 0 B, hT 1 φ.symm, hcounit]
    exact isComposite_const_inv_left (hL 1 1) (hL 1 2)
      ((chainPull (barObjects G) (d 1)).mapIso φ) (D.map (barMap G (d 2))) _
  · refine ⟨(FramedEdge.const ((chainPull (barObjects G) (d 0)).mapIso φ).symm).arrow (hL 1 1),
      ?_, ?_⟩
    · exact (congrArg₂ (fun u v => HoArrow.IsComposite u v _) (hface 1 A) (hface 1 B)).mpr hleft
    · erw [hT 0 φ]
      have h := FramedEdge.isComposite_const_symm (hL 1 1) (hL 1 2)
        ((chainPull (barObjects G) (d 0)).mapIso φ)
      exact (congrArg (fun x => HoArrow.IsComposite _ _ (HoArrow.id x))
        ((hedge 1 2).trans (congrArg isoNervePoint
          (face_eq_edge (barObjects G) W 0 0 1 2 1 2 (by decide)).symm))).mpr h
  · refine ⟨(FramedEdge.const ((chainPull (barObjects G) (d 2)).mapIso φ)).arrow (hL 1 1),
      ?_, ?_⟩
    · exact (congrArg₂ (fun u v => HoArrow.IsComposite u v _) (hface 1 C) (hface 1 D)).mpr hright
    · erw [hT 2 φ.symm]
      have h := FramedEdge.isComposite_const_symm (hL 1 1) (hL 1 2)
        ((chainPull (barObjects G) (d 2)).mapIso φ)
      exact (congrArg (fun x => HoArrow.IsComposite _ _ (HoArrow.id x))
        ((hedge 0 1).trans (congrArg isoNervePoint
          (face_eq_edge (barObjects G) W 2 0 1 2 0 1 (by decide)).symm))).mpr h

include hL in
/-- An adjunction cell presents the objects isomorphic to its two middle edges as an adjoint
pair. -/
theorem isAdjointPair_barColumns
    (h : AdmitsAdjoints.IsAdjunctionCell (barColumns G) (isoNervePoint W))
    {l r : (barObjects G).obj (op ⦋1⦌)} (el : l ≅ ed W 1 2) (er : r ≅ ed W 2 3) :
    AdmitsAdjoints.IsAdjointPair (barColumns G) (isoNervePoint l) (isoNervePoint r) := by
  have key : ∀ {x y : (barObjects G).obj (op ⦋1⦌)} (e : x ≅ y),
      HoArrow.IsIso ((FramedEdge.const (S := G.obj (1 : ℕ)) e).arrow (hL 1 1)) :=
    fun e => FramedEdge.isIso_arrow_const _ (hL 1 2) e
  exact ⟨_, h,
    ⟨_, key el, FramedEdge.src_arrow _ _,
      (FramedEdge.tgt_arrow _ _).trans (barColumns_map_point _ W).symm⟩,
    ⟨_, key er, FramedEdge.src_arrow _ _,
      (FramedEdge.tgt_arrow _ _).trans (barColumns_map_point _ W).symm⟩⟩

/-- The bar construction of the nerve has adjoints for 1-morphisms when every object over `⟨1⟩`
is the right and the left member of an adjoint pair in the columns. -/
theorem admitsAdjoints_of_forall_barColumns
    (h : ∀ x : (barObjects G).obj (op ⦋1⦌),
      (∃ l : (barObjects G).obj (op ⦋1⦌),
          AdmitsAdjoints.IsAdjointPair (barColumns G) (isoNervePoint l) (isoNervePoint x)) ∧
        ∃ r : (barObjects G).obj (op ⦋1⦌),
          AdmitsAdjoints.IsAdjointPair (barColumns G) (isoNervePoint x) (isoNervePoint r)) :
    AdmitsAdjoints 1 (deloopingSpace (gammaDoubleNerve G)) := by
  intro f
  let ι := deloopingCellsIso G
  let g := ((ι.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f
  have hf : ((ι.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g = f :=
    congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) ι.hom_inv_id
  have hg : isoNervePoint (isoNerveObj g) = g := isoNervePoint_isoNerveObj g
  obtain ⟨⟨l, hl⟩, r, hr⟩ := h (isoNerveObj g)
  refine ⟨⟨((ι.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (isoNervePoint l), ?_⟩,
    ((ι.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (isoNervePoint r), ?_⟩
  · exact (congrArg₂ (AdmitsAdjoints.IsAdjointPair _) rfl
      ((congrArg _ hg).trans hf)).mp (CobordismLow.DualLink.isAdjointPair_map ι.inv hl)
  · exact (congrArg₂ (AdmitsAdjoints.IsAdjointPair _) ((congrArg _ hg).trans hf) rfl).mp
      (CobordismLow.DualLink.isAdjointPair_map ι.inv hr)

end StandardForms.AnySize.Algebras
