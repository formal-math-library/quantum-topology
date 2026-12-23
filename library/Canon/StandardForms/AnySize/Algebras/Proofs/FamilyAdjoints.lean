import Canon.CobordismGeneral.Algebras.Proofs.AdjointCells
import Canon.StandardForms.AnySize.Algebras.Proofs.AdjointEdge
import Canon.StandardForms.AnySize.Algebras.Proofs.ChainGlueObj
import Canon.StandardForms.AnySize.Algebras.Proofs.FamilyExtension
import Canon.StandardForms.AnySize.Algebras.Proofs.FamilySegalMap
import Canon.StandardForms.AnySize.Algebras.Proofs.SeparableStrings

/-!
# The finite separable strings have adjoints

An adjunction cell of chains whose two middle 1-morphisms lie in a subobject cut out by a closed
property lies in it.  As finite separable chains of one bimodule have finite separable adjoints,
the nerve of the subobject on finite separable strings has adjoints.

## Main results

* `StandardForms.AnySize.Algebras.IsStringClosed.subProp_of_isAdjunctionCell`
* `StandardForms.AnySize.Algebras.hasAdjoints_finiteSeparable`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u + 1, u + 1}}
  {Q : ObjectProperty ((G.obj (1 : ℕ)).obj (op ⦋1⦌))}

/-- An adjunction cell is in the subobject when its two middle 1-morphisms are. -/
theorem IsStringClosed.subProp_of_isAdjunctionCell (hQ : IsStringClosed G Q)
    {W : (G.obj (1 : ℕ)).obj (op ⦋4⦌)}
    (hW : AdmitsAdjoints.IsAdjunctionCell (levelNerves (G.obj (1 : ℕ))) (isoNervePoint W))
    (hl : subProp G Q (1 : ℕ) (op ⦋1⦌) (chainEdge (G.obj (1 : ℕ)) W 1 2))
    (hr : subProp G Q (1 : ℕ) (op ⦋1⦌) (chainEdge (G.obj (1 : ℕ)) W 2 3)) :
    subProp G Q (1 : ℕ) (op ⦋4⦌) W := by
  obtain ⟨T⟩ := nonempty_iso_of_isAdjunctionCell hW
  have h34 : subProp G Q (1 : ℕ) (op ⦋1⦌) (chainEdge (G.obj (1 : ℕ)) W 3 4) := by
    refine hQ.subProp_of_iso ?_ hl
    exact eqToIso (face_eq_edge (G.obj (1 : ℕ)) W 0 0 1 2 1 2 (by decide)).symm ≪≫
      (chainPull (G.obj (1 : ℕ)) (SimplexCategory.δ (0 : Fin 3))).mapIso T ≪≫
      eqToIso (face_eq_edge (G.obj (1 : ℕ)) W 0 2 3 4 3 4 (by decide))
  have tail : subProp G Q (1 : ℕ) (op ⦋2⦌) (chainTriangle (G.obj (1 : ℕ)) W 2 3 4) := by
    refine hQ.subProp_glue 1 1 _ ?_ ?_
    · convert hr using 1
      refine (map_obj_map _ _ W).trans (congrArg (fun θ : ⦋1⦌ ⟶ ⦋4⦌ =>
        (chainPull (G.obj (1 : ℕ)) θ).obj W) (edge_ext rfl rfl))
    · convert h34 using 1
      refine (map_obj_map _ _ W).trans (congrArg (fun θ : ⦋1⦌ ⟶ ⦋4⦌ =>
        (chainPull (G.obj (1 : ℕ)) θ).obj W) (edge_ext rfl rfl))
  refine hQ.subProp_glue 2 2 W ?_ ?_
  · convert hQ.subProp_of_iso T.symm tail using 1
    refine congrArg (fun θ : ⦋2⦌ ⟶ ⦋4⦌ => (chainPull (G.obj (1 : ℕ)) θ).obj W) ?_
    ext i
    fin_cases i <;> rfl
  · convert tail using 1
    refine congrArg (fun θ : ⦋2⦌ ⟶ ⦋4⦌ => (chainPull (G.obj (1 : ℕ)) θ).obj W) ?_
    ext i
    fin_cases i <;> rfl

/-- An adjoint pair of chains downstairs of two 1-morphisms in the subobject gives an adjunction
cell in the subobject on 1-morphisms isomorphic to these. -/
theorem IsStringClosed.exists_isAdjunctionCell_fullSub (hQ : IsStringClosed G Q)
    {G' : SimplexCategoryᵒᵖ ⥤ Cat.{u + 1, u + 1}} (τ : G.obj (1 : ℕ) ⟶ G')
    (hfull : ∀ p, (τ.app p).toFunctor.Full) (hfaith : ∀ p, (τ.app p).toFunctor.Faithful)
    (hsurj : (τ.app (op ⦋4⦌)).toFunctor.EssSurj)
    (l r : ((fullSub G Q).obj (1 : ℕ)).obj (op ⦋1⦌))
    (h : AdmitsAdjoints.IsAdjointPair (levelNerves G')
      (isoNervePoint ((τ.app (op ⦋1⦌)).toFunctor.obj l.obj))
      (isoNervePoint ((τ.app (op ⦋1⦌)).toFunctor.obj r.obj))) :
    ∃ W, AdmitsAdjoints.IsAdjunctionCell (levelNerves ((fullSub G Q).obj (1 : ℕ)))
        (isoNervePoint W) ∧ Nonempty (l ≅ chainEdge _ W 1 2) ∧
      Nonempty (r ≅ chainEdge _ W 2 3) := by
  obtain ⟨W, hW, ⟨el⟩, ⟨er⟩⟩ := exists_isAdjunctionCell_of_isAdjointPair τ hfull hfaith hsurj h
  let W' : ((fullSub G Q).obj (1 : ℕ)).obj (op ⦋4⦌) :=
    ⟨W, hQ.subProp_of_isAdjunctionCell hW (hQ.subProp_of_iso el l.property)
      (hQ.subProp_of_iso er r.property)⟩
  exact ⟨W', isAdjunctionCell_of_fullyFaithful ((fullSubι G Q).app (1 : ℕ))
    (fun _ => ObjectProperty.full_ι _) (fun _ => ObjectProperty.faithful_ι _) hW (Iso.refl W),
    ⟨ObjectProperty.isoMk _ el⟩, ⟨ObjectProperty.isoMk _ er⟩⟩

variable (k : Type u) [Field k]

/-- The chain at the only label, as a map of simplicial categories. -/
def singleChainMap : (familyFunctor k).obj (1 : ℕ) ⟶ chainFunctor k where
  app p := (onlyChain k p.unop.len).toCatHom
  naturality _ _ _ := rfl

/-- The chain at the only label is essentially surjective. -/
theorem essSurj_onlyChain (p : ℕ) : (onlyChain k p).EssSurj where
  mem_essImage C :=
    let ⟨F, hF⟩ := exists_family_of_chains (m := 1) fun _ => C
    ⟨F, hF 0⟩

/-- **The nerve of the subobject on finite separable strings has adjoints.** -/
theorem hasAdjoints_finiteSeparable :
    HasAdjoints ((gammaDoubleNerve (fullSub (familyFunctor k) (finiteSeparableString k))).obj
      (1 : ℕ)) := by
  intro j hj hj'
  obtain rfl : j = 1 := by omega
  refine admitsAdjoints_doubleNerve fun E => ?_
  have hE : ((onlyChain k 1).obj E.obj).IsFiniteSeparable :=
    (subProp_finiteSeparableString_iff E.obj).1 E.property _
  have lift : ∀ C : Chain k 1, C.IsFiniteSeparable →
      ∃ F : ((fullSub (familyFunctor k) (finiteSeparableString k)).obj (1 : ℕ)).obj (op ⦋1⦌),
        Nonempty ((onlyChain k 1).obj F.obj ≅ C) := fun C hC => by
    obtain ⟨F, hF⟩ := exists_family_of_chains (m := 1) fun _ => C
    obtain ⟨e⟩ := hF 0
    refine ⟨⟨F, (subProp_finiteSeparableString_iff F).2
      (Family.isFiniteSeparable_of_singles F fun β => ?_)⟩, ⟨e⟩⟩
    obtain rfl := Fin.fin_one_eq_zero β
    exact hC.of_iso e.symm
  have hff : ∀ p, ((singleChainMap k).app p).toFunctor.Full := fun p =>
    inferInstanceAs (onlyChain k p.unop.len).Full
  have hfa : ∀ p, ((singleChainMap k).app p).toFunctor.Faithful := fun p =>
    inferInstanceAs (onlyChain k p.unop.len).Faithful
  have cell := fun l r => isStringClosed_finiteSeparableString.exists_isAdjunctionCell_fullSub
    (singleChainMap k) hff hfa (essSurj_onlyChain k 4) l r
  constructor
  · obtain ⟨R, hR, h⟩ :=
      Chain.exists_isAdjointPair_right (fun _ _ => Chain.exists_glue) _ hE
    obtain ⟨F, ⟨e⟩⟩ := lift R hR
    obtain ⟨W, hW, hl, -⟩ := cell E F (isAdjointPair_congr h (Iso.refl _) e)
    exact ⟨W, hW, hl⟩
  · obtain ⟨L, hL, h⟩ :=
      Chain.exists_isAdjointPair_left (fun _ _ => Chain.exists_glue) _ hE
    obtain ⟨F, ⟨e⟩⟩ := lift L hL
    obtain ⟨W, hW, -, hr⟩ := cell F E (isAdjointPair_congr h e (Iso.refl _))
    exact ⟨W, hW, hr⟩

end StandardForms.AnySize.Algebras
