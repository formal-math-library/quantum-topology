import Canon.TangleGeneral.Values.Proofs.Pointed.Caps
import Canon.TangleGeneral.Values.Proofs.Pointed.LoopFibre

/-!
# Based maps into the based plane

Maps out of a diagram into the based fibre which are constant at the base on a part are the maps
out of its spreading along `⦋1⦌` which are constant at the object on the sides.  So based maps into
the based plane are the maps out of cubes over it which are constant on the whole boundary.

## Main definitions

* `TangleGeneral.Values.spreadSides S`, `cubeSides j S`: the sides of a spreading and of a cube.
* `TangleGeneral.Values.basedOn S X x`: the maps constant at an object on a part.
* `TangleGeneral.Values.cubeBasedIso j S X x`: **based maps into the based plane**.

## Main results

* `TangleGeneral.Values.isPullback_loopBased`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Limits
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {n N : ℕ}

/-- The sides of a spreading: a constant first entry, or a simplex of the given part. -/
def spreadSides {W : Local.Diagram n} (S : Local.Sub W) :
    Local.Sub ((spread ⦋1⦌ n).obj W) :=
  Local.Sub.ofMem
    (fun {d l} z ↦
      (∀ a b, (z.1 : d.unop 0 ⟶ ⦋1⦌).toOrderHom a = (z.1 : d.unop 0 ⟶ ⦋1⦌).toOrderHom b)
      ∨ S.Mem (l := l) z.2)
    (fun g _ h ↦ h.imp id (S.mem_map g))
    fun a _ _ h ↦ h.imp (fun h _ _ ↦ h _ _) (S.mem_app ((tailPart n).map a))

/-- The sides of a cube over a diagram with a part. -/
def cubeSides (j : ℕ) {W : Local.Diagram 2} (S : Local.Sub W) : Local.Sub ((cube j).obj W) :=
  Nat.rec (motive := fun j ↦ Local.Sub ((cube j).obj W)) S (fun _ T ↦ spreadSides T) j

/-- The maps which are constant at an object on a part. -/
abbrev basedOn {W : Local.Diagram N} (S : Local.Sub W) (X : Local.Diagram N)
    (x : NUpleSimplicialSpace.Obj X) : SSet.{0} :=
  pullback (mapSpace.precomp S.ι X)
    (SSet.const (constVertex S.toDiagram x) : Δ[0] ⟶ _)

/-- The degenerate simplices at an object. -/
def objValue (X : Local.Diagram N) (x : NUpleSimplicialSpace.Obj X)
    (K : (Fin N → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) : (X.obj K).obj l :=
  (X.obj K).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
    ((X.map (toZero K.unop).op).app (op ⦋0⦌) x)

/-- The degenerate simplices at an object are kept by the maps. -/
theorem map_objValue {X : Local.Diagram N} (x : NUpleSimplicialSpace.Obj X)
    {K K' : (Fin N → SimplexCategory)ᵒᵖ} (a : K ⟶ K') (l : SimplexCategoryᵒᵖ) :
    (X.map a).app l (objValue X x K l) = objValue X x K' l := by
  unfold objValue
  rw [NatTrans.naturality_apply, ← NatTrans.comp_app_apply, ← X.map_comp]
  exact congrArg (fun t ↦ (X.obj K').map _ ((X.map t).app (op ⦋0⦌) x))
    (Quiver.Hom.unop_inj (funext fun _ ↦ Subsingleton.elim _ _))

/-- The values of the constant map at an object. -/
theorem const_constVertex_value {A X : Local.Diagram N} (x : NUpleSimplicialSpace.Obj X)
    {l m : SimplexCategoryᵒᵖ} (t : (Δ[0] : SSet.{0}).obj l) (K : (Fin N → SimplexCategory)ᵒᵖ)
    (z : (A.obj K ⊗ SSet.stdSimplex.obj l.unop).obj m) :
    ((((SSet.const (constVertex A x) : Δ[0] ⟶ _).app l t : _ ⟶ X)).app K).app m z =
      objValue X x K m :=
  rfl

/-- A based simplex has the degenerate value on its part. -/
theorem basedOn_value {W X : Local.Diagram N} (S : Local.Sub W) (x : NUpleSimplicialSpace.Obj X)
    {l m : SimplexCategoryᵒᵖ} (φ : (mapSpace W X).obj l) (t : (Δ[0] : SSet.{0}).obj l)
    (h : (mapSpace.precomp S.ι X).app l φ =
      (SSet.const (constVertex S.toDiagram x) : Δ[0] ⟶ _).app l t)
    {K : (Fin N → SimplexCategory)ᵒᵖ} (z : (W.obj K).obj m)
    (hz : S.Mem z) (u : (SSet.stdSimplex.obj l.unop).obj m) :
    ((φ : _ ⟶ X).app K).app m ((z, u) : (W.obj K).obj m × _) = objValue X x K m :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h K) m)
    ((⟨z, hz⟩, u) : (S.toDiagram.obj K).obj m × _))

variable {W : Local.Diagram n} (S : Local.Sub W) {X : Local.Diagram (n + 1)}
  (x : NUpleSimplicialSpace.Obj X)

/-- A simplex of the based fibre has the object at its two ends. -/
theorem endMap_loop {K : (Fin n → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
    (y : ((loopFibre X x).obj K).obj m) (v : Fin 2) :
    ((endMap X v).app K).app m y.1 = objValue X x ((consIndex ⦋0⦌ n).op.obj K) m := by
  have h := y.2
  induction v using Fin.cases with
  | zero => exact congrArg Prod.fst h
  | succ v =>
    rw [Fin.eq_zero v]
    exact congrArg Prod.snd h

/-- The degenerate simplices at the base of the based fibre. -/
theorem objValue_loopPoint (K : (Fin n → SimplexCategory)ᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    (objValue (loopFibre X x) (loopPoint X x) K m).1 =
      objValue X x ((consIndex ⦋1⦌ n).op.obj K) m :=
  ((congrArg (fun t ↦ (X.obj ((consIndex ⦋1⦌ n).op.obj K)).map
      (SimplexCategory.const m.unop ⦋0⦌ 0).op t) <| by
    change (X.map ((consIndex ⦋1⦌ n).map (toZero K.unop)).op).app (op ⦋0⦌)
      ((X.map (toZero ((consIndex ⦋1⦌ n).obj (zeroIndex n))).op).app (op ⦋0⦌) x) = _
    rw [← NatTrans.comp_app_apply, ← X.map_comp]
    exact congrArg (fun t ↦ (X.map t).app (op ⦋0⦌) x)
      (Quiver.Hom.unop_inj (funext fun _ ↦ Subsingleton.elim _ _))))

/-- **Maps into the based fibre which are based on a part are the maps out of the spreading which
are based on its sides.** -/
theorem isPullback_loopBased :
    IsPullback
      (pullback.fst (mapSpace.precomp S.ι (loopFibre X x))
          (SSet.const (constVertex S.toDiagram (loopPoint X x)) : Δ[0] ⟶ _) ≫
        mapSpace.postcomp W (loopSub X x).ι ≫ (spreadMaps ⦋1⦌ W X).inv)
      (pullback.snd _ _) (mapSpace.precomp (spreadSides S).ι X)
      (SSet.const (constVertex (spreadSides S).toDiagram x) : Δ[0] ⟶ _) := by
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext e
    let φ : W ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ loopFibre X x :=
      (pullback.fst (mapSpace.precomp S.ι (loopFibre X x)) _).app l e
    have hφ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := mapSpace.precomp S.ι (loopFibre X x))
      (g := (SSet.const (constVertex S.toDiagram (loopPoint X x)) : Δ[0] ⟶ _))) l) e
    refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun m ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    obtain ⟨⟨⟨f, w⟩, hw⟩, u⟩ := z
    let y : ((loopFibre X x).obj ((tailPart n).obj d)).obj m :=
      (φ.app ((tailPart n).obj d)).app m ((w, u) : (W.obj _).obj m × _)
    change (X.map (headMapOf d f)).app m y.1 = objValue X x d m
    rcases hw with hw | hw
    · refine Eq.trans ?_ (map_objValue x (headMapOf d (SimplexCategory.const (d.unop 0) ⦋0⦌ 0)) m)
      rw [← endMap_loop x y ((f : d.unop 0 ⟶ ⦋1⦌).toOrderHom 0)]
      change _ = (X.map _).app m ((X.map ((vertexIncl n _).app _).op).app m y.1)
      rw [← NatTrans.comp_app_apply, ← X.map_comp]
      refine congrArg (fun t ↦ (X.map t).app m y.1) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
      induction i using Fin.cases with
      | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦ hw a 0))
      | succ i =>
        change 𝟙 (d.unop i.succ) = 𝟙 (d.unop i.succ) ≫ 𝟙 (d.unop i.succ)
        exact (Category.comp_id _).symm
    · rw [show y = objValue (loopFibre X x) (loopPoint X x) ((tailPart n).obj d) m from
        basedOn_value S (loopPoint X x) φ ((pullback.snd (mapSpace.precomp S.ι (loopFibre X x))
          (SSet.const (constVertex S.toDiagram (loopPoint X x)) : Δ[0] ⟶ _)).app l e) hφ w hw u,
        objValue_loopPoint]
      exact map_objValue x _ m
  · intro e e' h
    have h₁ : (pullback.fst (mapSpace.precomp S.ι (loopFibre X x)) _).app l e =
        (pullback.fst (mapSpace.precomp S.ι (loopFibre X x)) _).app l e' := by
      refine (cancel_mono (loopSub X x).ι).1 ?_
      exact (isIso_iff_bijective ((spreadMaps ⦋1⦌ W X).inv.app l)).1 inferInstance |>.1 h.1
    exact Types.ext_of_isPullback ((IsPullback.of_hasPullback _ _).map
      ((evaluation _ _).obj l)) h₁ h.2
  · intro ψ t hψ
    let v : W ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ (consIndex ⦋1⦌ n).op ⋙ X :=
      (spreadMaps ⦋1⦌ W X).hom.app l ψ
    have hv : ∀ {K : (Fin n → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
        (z : ((W ⋙ tensorRight (SSet.stdSimplex.obj l.unop)).obj K).obj m),
        (loopSub X x).Mem ((v.app K).app m z) := fun {K m} z ↦ by
      have key : ∀ k : Fin 2, ((endMap X k).app K).app m ((v.app K).app m z) =
          objValue X x ((consIndex ⦋0⦌ n).op.obj K) m := fun k ↦ by
        have e := ConcreteCategory.congr_hom (NatTrans.congr_app ((ψ : _ ⟶ X).naturality
          ((vertexIncl n k).app K.unop).op) m)
          (((𝟙 ⦋1⦌, z.1), z.2) : (((⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) × (W.obj K).obj m) × _)
        refine e.symm.trans ?_
        exact basedOn_value (spreadSides S) x ψ t hψ _ (Or.inl fun _ _ ↦ rfl) _
      exact Prod.ext (key 0) (key 1)
    let φ : (mapSpace W (loopFibre X x)).obj l := Local.Sub.lift v (loopSub X x) hv
    have hφ : (mapSpace.precomp S.ι (loopFibre X x)).app l φ =
        (SSet.const (constVertex S.toDiagram (loopPoint X x)) : Δ[0] ⟶ _).app l t := by
      refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun m ↦
        ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
      refine Eq.trans ?_ (objValue_loopPoint x K m).symm
      exact basedOn_value (spreadSides S) x ψ t hψ (K := (consIndex ⦋1⦌ n).op.obj K)
        ((𝟙 ⦋1⦌, z.1.1) : ((⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) × (W.obj K).obj m) (Or.inr z.1.2) z.2
    let c : Δ[0] ⟶ mapSpace S.toDiagram (loopFibre X x) :=
      SSet.const (constVertex S.toDiagram (loopPoint X x))
    obtain ⟨e, he₁, he₂⟩ := Types.exists_of_isPullback
      ((IsPullback.of_hasPullback (mapSpace.precomp S.ι (loopFibre X x)) c).map
        ((evaluation SimplexCategoryᵒᵖ Type).obj l)) φ t hφ
    refine ⟨e, ?_, he₂⟩
    change (spreadMaps ⦋1⦌ W X).inv.app l ((mapSpace.postcomp W (loopSub X x).ι).app l
      ((pullback.fst (mapSpace.precomp S.ι (loopFibre X x)) c).app l e)) = ψ
    rw [show (pullback.fst (mapSpace.precomp S.ι (loopFibre X x)) c).app l e = φ from he₁]
    have hφv : (mapSpace.postcomp W (loopSub X x).ι).app l φ =
        (spreadMaps ⦋1⦌ W X).hom.app l ψ := Local.Sub.lift_ι v (loopSub X x) hv
    have key : ∀ {A B : SSet.{0}} (i : A ≅ B) (a : A.obj l), i.inv.app l (i.hom.app l a) = a :=
      fun {A B} i a ↦ by rw [← NatTrans.comp_app_apply, i.hom_inv_id]; rfl
    exact (congrArg (fun y ↦ (spreadMaps ⦋1⦌ W X).inv.app l y) hφv).trans
      (key (spreadMaps ⦋1⦌ W X) ψ)

/-- Based maps into the based fibre, as based maps out of the spreading. -/
def loopBasedIso :
    basedOn S (loopFibre X x) (loopPoint X x) ≅ basedOn (spreadSides S) X x :=
  (isPullback_loopBased S x).isoPullback

/-- **Based maps into the based plane are the maps out of cubes based on the boundary.** -/
def cubeBasedIso (j : ℕ) {W : Local.Diagram 2} (S : Local.Sub W) :
    (X : Local.Diagram (j + 2)) → (x : NUpleSimplicialSpace.Obj X) →
      (basedOn S (basedPlane j X x) (basedPoint j X x) ≅ basedOn (cubeSides j S) X x) :=
  Nat.rec (motive := fun j ↦ (X : Local.Diagram (j + 2)) → (x : NUpleSimplicialSpace.Obj X) →
      (basedOn S (basedPlane j X x) (basedPoint j X x) ≅ basedOn (cubeSides j S) X x))
    (fun _ _ ↦ Iso.refl _)
    (fun j F X x ↦ F (loopFibre X x) (loopPoint X x) ≪≫ loopBasedIso (cubeSides j S) x) j

end TangleGeneral.Values
