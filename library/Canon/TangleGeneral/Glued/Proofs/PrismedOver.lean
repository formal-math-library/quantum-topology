import Canon.TangleGeneral.Glued.Proofs.SingularOverFibration

/-!
# Families of diagrams times their simplices

A family of diagrams over the simplices of `T`, times these simplices, is a family of the kind
out of which one takes maps.  A common base, members of a product and a receiver give maps of
such families, and conditions on the faces of the diagrams give those for the fibration.

## Main definitions

* `TangleGeneral.Glued.prismedOver D`: the members times their simplices.
* `TangleGeneral.Glued.baseOver`, `graphOver`, `receiveOver`: the maps into and out of them.

## Main results

* `TangleGeneral.Glued.meetsOver_baseOver`: the conditions on the diagrams.
* `TangleGeneral.Glued.memberSection_graphOver`: the values of sections at members.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplexCategory
open TangleGeneral.Local (Diagram Sub IsLocal prism prismed graphApp tensorFst tensorMapIso
  injective_app_of_mono)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Glued

variable {N : ℕ} {T : SSet.{0}}

/-- **The members times their simplices.** -/
def prismedOver (D : (Functor.Elements T)ᵒᵖ ⥤ Diagram N) :
    (Functor.Elements T)ᵒᵖ ⥤ Diagram N where
  obj e := D.obj e ⋙ tensorRight (SSet.stdSimplex.obj ((elementDegree T).obj e))
  map f := Functor.whiskerRight (D.map f) _ ≫
    Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map
      (SSet.stdSimplex.map ((elementDegree T).map f)))
  map_id e := by
    refine diagram_hom_ext fun K l z ↦ Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (D.map_id e) K) l) z.1
    · exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv z.2))
  map_comp {a b c} f g := by
    refine diagram_hom_ext fun K l z ↦ Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (D.map_comp f g) K) l) z.1
    · exact SSet.stdSimplex.objEquiv.injective (Category.assoc
        (SSet.stdSimplex.objEquiv z.2) ((elementDegree T).map f) ((elementDegree T).map g)).symm

variable {D : (Functor.Elements T)ᵒᵖ ⥤ Diagram N} {A E R Z : Diagram N}

/-- A common base of the members, times their simplices. -/
def baseOver (b : (Functor.const _).obj E ⟶ D) : elementDegree T ⋙ prism E ⟶ prismedOver D where
  app e := Functor.whiskerRight (b.app e) (tensorRight (SSet.stdSimplex.obj _))
  naturality e e' f := by
    refine diagram_hom_ext fun K l z ↦ Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (b.naturality f) K) l) z.1

/-- Members of a product with the simplices, by their graphs. -/
def graphOver (a : elementDegree T ⋙ prism A ⟶ D) : elementDegree T ⋙ prism A ⟶ prismedOver D where
  app e := graphApp (a.app e)
  naturality e e' f := by
    refine diagram_hom_ext fun K l z ↦ Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (a.naturality f) K) l) z

/-- A receiver of the members. -/
def receiveOver (f : D ⟶ (Functor.const _).obj R) : prismedOver D ⟶ elementDegree T ⋙ prism R where
  app e := Functor.whiskerRight (f.app e) (tensorRight (SSet.stdSimplex.obj _))
  naturality e e' g := by
    refine diagram_hom_ext fun K l z ↦ Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (f.naturality g) K) l) z.1

/-- A base followed by a receiver is the map of the base. -/
theorem baseOver_receiveOver (b : (Functor.const _).obj E ⟶ D) (f : D ⟶ (Functor.const _).obj R)
    (g : E ⟶ R) (h : ∀ e, b.app e ≫ f.app e = g) :
    baseOver b ≫ receiveOver f = Functor.whiskerLeft (elementDegree T) (prismMap g) := by
  refine NatTrans.ext (funext fun e ↦ diagram_hom_ext fun K l z ↦ Prod.ext ?_ rfl)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h e) K) l) z.1

/-- Two operators into two faces with the same composite factor through the common face. -/
theorem exists_common_face_factor {l : SimplexCategory} {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j)
    (t t' : l ⟶ ⦋n + 1⦌) (e : t ≫ δ i.castSucc = t' ≫ δ j.succ) :
    ∃ q : l ⟶ ⦋n⦌, q ≫ δ j = t ∧ q ≫ δ i = t' := by
  obtain ⟨q, rfl⟩ := eq_comp_δ_of_not_surjective' t j fun x hx ↦
    Fin.succAbove_ne j.succ (t'.toOrderHom x) (by
      refine (congrArg (fun f ↦ f.toOrderHom x) e).symm.trans
        (show i.castSucc.succAbove (t.toOrderHom x) = j.succ from ?_)
      rw [hx, Fin.succAbove_castSucc_of_le _ _ hij])
  rw [Category.assoc, ← δ_comp_δ hij, ← Category.assoc, cancel_mono] at e
  exact ⟨q, rfl, e⟩

variable (Z) in
/-- **The values of sections at members**: restriction along a family of members of `R` which
gives them. -/
theorem memberSection_graphOver (a : elementDegree T ⋙ prism A ⟶ D)
    (f : D ⟶ (Functor.const _).obj R) (att : A ⋙ tensorRight T ⟶ R)
    (h : ∀ (m : SimplexCategory) (s : T.obj (op m)),
      a.app (element s) ≫ f.app (element s) = simplexOfParams A s ≫ att) :
    memberSection Z (receiveOver f) ≫ sectionSpaceι _ ≫
        (ihom T).map (singOverValue Z (graphOver a)) =
      mapSpace.precomp att Z ≫ (tensorMapIso A Z T).hom := by
  refine memberSection_value_eq_precomp Z _ _ att fun m s ↦
    diagram_hom_ext fun K l z ↦ Prod.ext ?_ rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h m s) K) l) z

/-- **Faces of the diagrams which are local, injective and meet give a fibration.** -/
theorem meetsOver_baseOver (b : (Functor.const _).obj E ⟶ D) (hb : ∀ e, Mono (b.app e))
    (hδ : ∀ n (s : T _⦋n + 1⦌) (i : Fin (n + 2)), Mono (D.map (face s i)))
    (hrange : ∀ n (s : T _⦋n + 1⦌) (i : Fin (n + 2)) {K : (Fin N → SimplexCategory)ᵒᵖ}
      {l : SimplexCategoryᵒᵖ} (y : ((D.obj (element (T.δ i s))).obj K).obj l),
      (Sub.range (b.app (element s))).Mem (((D.map (face s i)).app K).app l y) →
        (Sub.range (b.app (element (T.δ i s)))).Mem y)
    (hface : ∀ n (i j : Fin (n + 2)), i ≤ j → ∀ (s : T _⦋n + 2⦌) (s' : T _⦋n⦌)
      (h₁ : T.map (δ j).op (T.δ i.castSucc s) = s') (h₂ : T.map (δ i).op (T.δ j.succ s) = s')
      {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (y : ((D.obj (element (T.δ i.castSucc s))).obj K).obj l)
      (y' : ((D.obj (element (T.δ j.succ s))).obj K).obj l),
      ((D.map (face s i.castSucc)).app K).app l y = ((D.map (face s j.succ)).app K).app l y' →
        ∃ z, ((D.map (elementMap (δ j).op h₁)).app K).app l z = y ∧
          ((D.map (elementMap (δ i).op h₂)).app K).app l z = y')
    (hloc : ∀ n (s : T _⦋n + 1⦌) (i : Fin (n + 2)), IsLocal (D.map (face s i))) :
    MeetsOver (baseOver b) where
  mono e := by
    have := hb e
    exact Local.mono_whiskerRight (b.app e) (SSet.stdSimplex.obj ((elementDegree T).obj e))
  mono_δ n s i :=
    (NatTrans.mono_iff_mono_app _).2 fun K ↦ (NatTrans.mono_iff_mono_app _).2 fun l ↦
      (mono_iff_injective _).2 fun x y e ↦ by
        have := hδ n s i
        refine Prod.ext (injective_app_of_mono (D.map (face s i)) K l (congrArg Prod.fst e :)) ?_
        refine SSet.stdSimplex.objEquiv.injective ((cancel_mono (δ i)).1 ?_)
        exact congrArg SSet.stdSimplex.objEquiv (congrArg Prod.snd e :)
  mem_range n s i K l := fun ⟨y, t⟩ ⟨⟨x, u⟩, e⟩ ↦ by
    obtain ⟨x', hx'⟩ := hrange n s i y ⟨x, (congrArg Prod.fst e :)⟩
    exact ⟨(x', t), Prod.ext hx' rfl⟩
  exists_face n i j hij s s' h₁ h₂ K l := fun ⟨y, t⟩ ⟨y', t'⟩ e ↦ by
    obtain ⟨w, hw, hw'⟩ := hface n i j hij s s' h₁ h₂ y y' (congrArg Prod.fst e :)
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    obtain ⟨t', rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t'
    obtain ⟨q, rfl, rfl⟩ := exists_common_face_factor hij t t'
      (congrArg SSet.stdSimplex.objEquiv (congrArg Prod.snd e :))
    exact ⟨(w, SSet.stdSimplex.objEquiv.symm q), Prod.ext hw rfl, Prod.ext hw' rfl⟩
  local_δ n s i := by
    refine IsLocal.of_comp_right (Local.isLocal_tensorFst (D.obj (element s)) (n + 1)) ?_
    exact (show (prismedOver D).map (face s i) ≫ tensorFst _ Δ[n + 1] =
      tensorFst _ Δ[n] ≫ D.map (face s i) from rfl) ▸
        (Local.isLocal_tensorFst _ n).comp (hloc n s i)
  local_part n i := by
    refine IsLocal.of_comp_right (Local.isLocal_tensorFst E (n + 1)) ?_
    exact (show (prism E).map (δ i) ≫ tensorFst E Δ[n + 1] = tensorFst E Δ[n] from rfl) ▸
      Local.isLocal_tensorFst E n

end TangleGeneral.Glued
