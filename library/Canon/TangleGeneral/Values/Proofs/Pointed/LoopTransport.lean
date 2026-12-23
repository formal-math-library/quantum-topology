import Canon.TangleGeneral.Values.Proofs.Pointed.LoopFibre

/-!
# Transport of based fibres

Let the indices of one diagram be read in another by functors compatible with putting a first
entry, up to an isomorphism, and let the first diagram so read be isomorphic to the second.  Then
the based fibre of the first, so read, is the based fibre of the second at the image of the
object, and the degenerate loops correspond.

## Main results

* `TangleGeneral.Values.mem_loopSub_iff`
* `TangleGeneral.Values.loopFibreTransport`, `loopFibreTransport_loopPoint`
* `TangleGeneral.Values.loopFibreCongr`: isomorphic diagrams have isomorphic based fibres.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismGeneral.Values (consIndex)

noncomputable section

namespace TangleGeneral.Values

/-- The degenerate simplices of an object. -/
abbrev objDegenerate {N : ℕ} (X : Local.Diagram N) (x : NUpleSimplicialSpace.Obj X)
    (l : SimplexCategoryᵒᵖ) : (X.obj (op (zeroIndex N))).obj l :=
  (SSet.const x : Δ[0] ⟶ _).app l
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0))

variable {n m : ℕ}

/-- The simplices of the based fibre have the object at both ends. -/
theorem mem_loopSub_iff {Y : Local.Diagram (n + 1)} {y : NUpleSimplicialSpace.Obj Y}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((consIndex ⦋1⦌ n).op ⋙ Y).obj K).obj l) :
    z ∈ ((loopSub Y y).set K).obj l ↔ ∀ v, ((endMap Y v).app K).app l z =
      (Y.map (toZero ((consIndex ⦋0⦌ n).obj K.unop)).op).app l (objDegenerate Y y l) := by
  have e : ((NUpleSimplicialSpace.objPoint Y y).app K).app l
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0)) =
      (Y.map (toZero ((consIndex ⦋0⦌ n).obj K.unop)).op).app l (objDegenerate Y y l) :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.const_comp y (Y.map _)).symm l) _).trans
      (NatTrans.comp_app_apply _ _ _ _)
  constructor
  · intro h
    exact Fin.forall_fin_two.2 ⟨(congrArg Prod.fst h).trans
      ((congrArg _ (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))).trans e),
      (congrArg Prod.snd h).trans
      ((congrArg _ (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))).trans e)⟩
  · intro h
    exact Prod.ext ((h 0).trans (e.symm.trans (congrArg _
        (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))))
      ((h 1).trans (e.symm.trans (congrArg _
        (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))))

variable {F : (Fin n → SimplexCategory) ⥤ (Fin m → SimplexCategory)}
  {G : (Fin (n + 1) → SimplexCategory) ⥤ (Fin (m + 1) → SimplexCategory)}
  (σ : consFunctor n ⋙ G ≅ (𝟭 SimplexCategory).prod F ⋙ consFunctor m)
  {X : Local.Diagram (m + 1)} {Y : Local.Diagram (n + 1)} (e : G.op ⋙ X ≅ Y)

/-- The levels with a fixed first entry correspond. -/
def levelTransport (q : SimplexCategory) :
    F.op ⋙ (consIndex q m).op ⋙ X ≅ (consIndex q n).op ⋙ Y :=
  NatIso.ofComponents
    (fun K ↦ X.mapIso (σ.app (q, K.unop)).op ≪≫ e.app (op ((consIndex q n).obj K.unop)))
    fun {K K'} f ↦ by
      refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (X.map (σ.hom.app (q, K.unop)).op ≫ ·)
        (e.hom.naturality ((consIndex q n).map f.unop).op))
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (· ≫ e.hom.app _) ?_
      exact ((X.map_comp _ _).symm.trans (congrArg X.map (congrArg Quiver.Hom.op
        (σ.hom.naturality (Prod.mkHom (𝟙 q) f.unop)).symm))).trans (X.map_comp _ _)

/-- The correspondence commutes with the ends. -/
theorem endMap_comp_levelTransport (v : Fin 2) (K : Fin n → SimplexCategory) :
    (endMap X v).app (op (F.obj K)) ≫ (levelTransport σ e ⦋0⦌).hom.app (op K) =
      (levelTransport σ e ⦋1⦌).hom.app (op K) ≫ (endMap Y v).app (op K) := by
  let g : ((⦋0⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K) :=
    Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 K)
  have hg : ((𝟭 SimplexCategory).prod F ⋙ consFunctor m).map g =
      (vertexIncl m v).app (F.obj K) :=
    congrArg (fun t ↦ (consFunctor m).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) t))
      (F.map_id K)
  have h := σ.hom.naturality g
  rw [hg] at h
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (X.map (σ.hom.app (⦋1⦌, K)).op ≫ ·)
    (e.hom.naturality ((consFunctor n).map g).op))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ e.hom.app _) (((X.map_comp _ _).symm.trans
    (congrArg X.map (congrArg Quiver.Hom.op h.symm))).trans (X.map_comp _ _))

/-- The correspondence carries degenerate images of objects to degenerate images. -/
theorem map_toZero_comp_levelTransport (q : SimplexCategory) (K : Fin n → SimplexCategory) :
    X.map (toZero ((consIndex q m).obj (F.obj K))).op ≫
        (levelTransport σ e q).hom.app (op K) =
      (X.map (toZero (G.obj (zeroIndex (n + 1)))).op ≫ e.hom.app (op (zeroIndex (n + 1)))) ≫
        Y.map (toZero ((consIndex q n).obj K)).op := by
  rw [Category.assoc, ← e.hom.naturality]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.app _) ?_).trans
    (Category.assoc _ _ _))
  exact ((X.map_comp _ _).symm.trans (congrArg X.map (Quiver.Hom.unop_inj
    (hom_zeroIndex_ext _ _)))).trans (X.map_comp _ _)

variable {x : NUpleSimplicialSpace.Obj X} {y : NUpleSimplicialSpace.Obj Y}
  (hy : (X.map (toZero (G.obj (zeroIndex (n + 1)))).op ≫
    e.hom.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) x = y)

include hy in
/-- The degenerate simplices of an object go to those of its image. -/
theorem objDegenerate_transport (q : SimplexCategory) (K : Fin n → SimplexCategory)
    (l : SimplexCategoryᵒᵖ) :
    ((levelTransport σ e q).hom.app (op K)).app l
        ((X.map (toZero ((consIndex q m).obj (F.obj K))).op).app l (objDegenerate X x l)) =
      (Y.map (toZero ((consIndex q n).obj K)).op).app l (objDegenerate Y y l) := by
  subst hy
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (map_toZero_comp_levelTransport σ e q K) l) _).trans
    ((NatTrans.comp_app_apply _ _ _ _).trans (congrArg _ ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.const_comp x
    (X.map (toZero (G.obj (zeroIndex (n + 1)))).op ≫ e.hom.app (op (zeroIndex (n + 1))))) l) _

include hy in
/-- The correspondence keeps the simplices with the object at both ends. -/
theorem levelTransport_mem_loopSub_iff {K : Fin n → SimplexCategory} {l : SimplexCategoryᵒᵖ}
    (z : (((consIndex ⦋1⦌ m).op ⋙ X).obj (op (F.obj K))).obj l) :
    ((levelTransport σ e ⦋1⦌).hom.app (op K)).app l z ∈ ((loopSub Y y).set (op K)).obj l ↔
      z ∈ ((loopSub X x).set (op (F.obj K))).obj l := by
  rw [mem_loopSub_iff, mem_loopSub_iff]
  refine forall_congr' fun v ↦ ?_
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (endMap_comp_levelTransport σ e v K) l) z
  rw [← objDegenerate_transport σ e hy ⦋0⦌ K l]
  exact ⟨fun h' ↦ (((levelTransport σ e ⦋0⦌).app (op K)).app l).toEquiv.injective
    (h.trans h'), fun h' ↦ h.symm.trans
      (congrArg (((levelTransport σ e ⦋0⦌).hom.app (op K)).app l) h')⟩

/-- **Based fibres are transported.** -/
def loopFibreTransport : F.op ⋙ loopFibre X x ≅ loopFibre Y y :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents
      (fun l ↦ Equiv.toIso
        (Equiv.subtypeEquiv (((levelTransport σ e ⦋1⦌).app K).app l).toEquiv
          fun z ↦ (levelTransport_mem_loopSub_iff σ e hy z).symm))
      fun f ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext (NatTrans.naturality_apply ((levelTransport σ e ⦋1⦌).hom.app K) f z.1))
    fun f ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      Subtype.ext (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((levelTransport σ e ⦋1⦌).hom.naturality f) l) z.1)

/-- The degenerate loops correspond. -/
theorem loopFibreTransport_loopPoint :
    (((loopFibre X x).map (toZero (F.obj (zeroIndex n))).op ≫
      (loopFibreTransport σ e hy).hom.app (op (zeroIndex n))).app (op ⦋0⦌) (loopPoint X x)) =
      loopPoint Y y := by
  subst hy
  refine Subtype.ext ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (map_toZero_comp_levelTransport σ e ⦋1⦌ (zeroIndex n)) (op ⦋0⦌)) x
  refine Eq.trans ?_ h
  refine congrArg (((levelTransport σ e ⦋1⦌).hom.app (op (zeroIndex n))).app (op ⦋0⦌)) ?_
  have hc : X.map (toZero ((consIndex ⦋1⦌ m).obj (zeroIndex m))).op ≫
      X.map ((consIndex ⦋1⦌ m).map (toZero (F.obj (zeroIndex n)))).op =
      X.map (toZero ((consIndex ⦋1⦌ m).obj (F.obj (zeroIndex n)))).op :=
    (X.map_comp _ _).symm.trans (congrArg X.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))
  exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) x)

section Congr

variable {N : ℕ} {A B : Local.Diagram (N + 1)} (e : A ≅ B) {a : NUpleSimplicialSpace.Obj A}
  {b : NUpleSimplicialSpace.Obj B} (h : (e.hom.app (op (zeroIndex (N + 1)))).app (op ⦋0⦌) a = b)

/-- The arrow from the objects to themselves acts as the identity. -/
theorem map_toZero_zeroIndex {k : ℕ} (D : Local.Diagram k) :
    D.map (toZero (zeroIndex k)).op = 𝟙 _ :=
  (congrArg (fun t ↦ D.map t.op) (hom_zeroIndex_ext _ (𝟙 _))).trans (D.map_id _)

include h in
/-- The value at an object after the identity arrow. -/
theorem app_map_toZero_zeroIndex :
    (A.map (toZero (zeroIndex (N + 1))).op ≫ e.hom.app (op (zeroIndex (N + 1)))).app (op ⦋0⦌) a =
      b := by
  rw [map_toZero_zeroIndex, Category.id_comp]
  exact h

/-- **Isomorphic diagrams have isomorphic based fibres.** -/
def loopFibreCongr : loopFibre A a ≅ loopFibre B b :=
  loopFibreTransport (F := 𝟭 _) (G := 𝟭 _) (Iso.refl _) e (app_map_toZero_zeroIndex e h)

/-- The degenerate loops of isomorphic diagrams correspond. -/
theorem loopFibreCongr_loopPoint :
    ((loopFibreCongr e h).hom.app (op (zeroIndex N))).app (op ⦋0⦌) (loopPoint A a) =
      loopPoint B b :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg (· ≫ (loopFibreCongr e h).hom.app (op (zeroIndex N)))
      (map_toZero_zeroIndex (loopFibre A a))).trans (Category.id_comp _)) (op ⦋0⦌)) _).symm.trans
    (loopFibreTransport_loopPoint (F := 𝟭 _) (G := 𝟭 _) (Iso.refl _) e
      (app_map_toZero_zeroIndex e h))

end Congr

end TangleGeneral.Values

end
