import Canon.Other.Proofs.Lemmas.Algebra.MoritaBicategory.StellarHomCell
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.HomSquares

/-!
# Maps of bimodules and the squares at the elbows

A map between the bimodules of two morphisms of stellar algebras commutes with their squares at
the turned elbow exactly if it is compatible on the inverse bimodules of the transferred contexts,
and the map of a 2-morphism commutes with the squares at both elbows.
-/

universe u

namespace Canon.StellarHom

open CategoryTheory Bicategory Alg2
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {A B : Alg2 k} {S : StellarStructure A} {T : StellarStructure B}
  {f g : StellarHom S T}

/-- Two copies of a map of bimodules on a pure tensor. -/
lemma app_pairMap (φ : f.context.hom ⟶ g.context.hom) (p q : space f.context.hom) :
    app (tensorHom₂ φ φ) (f.pairElt p q) = g.pairElt (app φ p) (app φ q) :=
  app_tensorMap_tmk φ φ p q

/-- Two copies of a map of bimodules beside the source's turned elbow, on a named element. -/
lemma app_coevIso_pairMap (φ : f.context.hom ⟶ g.context.hom) (p q : space f.context.hom)
    (n : space S.context.inv) :
    app (coevMor S.context ◁ tensorHom₂ φ φ) (app f.coevIso.hom (f.coevName p n q)) =
      app g.coevIso.hom (g.coevName (app φ p) n (app φ q)) := by
  refine (congrArg (app (coevMor S.context ◁ tensorHom₂ φ φ)) (f.coevMap_coevName p q n)).trans ?_
  refine (app_whiskerLeft_cmk (coevMor S.context) f.pairHom (tensorHom₂ φ φ) (f.pairElt p q)
    (coevElt S.context n)).trans ?_
  rw [app_pairMap]
  exact (g.coevMap_coevName _ _ n).symm

/-- Commuting with the squares at the turned elbow is compatibility on the inverse bimodules. -/
theorem coevIso_natural_iff (φ : f.context.hom ⟶ g.context.hom) :
    f.coevIso.hom ≫ coevMor S.context ◁ tensorHom₂ φ φ = g.coevIso.hom ↔ IsInvCompatible φ := by
  constructor
  · intro h p n q
    have h' := congrArg (fun η => app η (f.coevName p n q)) h
    rw [app_comp, app_coevIso_pairMap] at h'
    have h'' := congrArg (app g.coevIso.inv) h'
    rw [app_inv_app_hom, app_inv_app_hom] at h''
    exact (coevElt T.context).injective h''
  · intro h
    refine hom₂_ext fun z => ?_
    obtain ⟨n, rfl⟩ := (coevElt T.context).surjective z
    obtain ⟨w, rfl⟩ : ∃ w, app f.iso.invIso.hom w = n := ⟨_, app_hom_app_inv f.iso.invIso n⟩
    induction w using transferMkInv_induction with
    | zero => simp only [map_zero]
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | mk p n q =>
      refine (app_comp f.coevIso.hom _ (f.coevName p n q)).trans
        ((app_coevIso_pairMap φ p q n).trans ?_)
      exact congrArg (fun x => app g.coevIso.hom (coevElt T.context x)) (h p n q)

/-- The map of a 2-morphism commutes with the squares at the elbow. -/
theorem Hom₂.evIso_natural (α : Hom₂ f g) :
    tensorHom₂ α.iso.homIso.hom α.iso.homIso.hom ▷ evMor T.context ≫ g.evIso.hom =
      f.evIso.hom := by
  refine hom₂_ext fun z => LinearMap.congr_fun (cmk_ext f.pairHom (evMor T.context)
    fun n w => ?_) z
  obtain ⟨n, rfl⟩ := (evElt T.context).surjective n
  obtain ⟨x, rfl⟩ : ∃ x, app f.iso.homIso.hom x = n := ⟨_, app_hom_app_inv f.iso.homIso n⟩
  induction x using transferMk_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply]
    exact congrArg₂ (· + ·) hx hx'
  | mk y m x =>
    induction w using tmk_induction with
    | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
        ((map_zero _).symm.trans (congrArg _ (map_zero _).symm)))
    | add w w' hw hw' =>
      exact (congrArg _ (map_add _ w w')).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hw hw').trans ((map_add _ _ _).symm.trans
          (congrArg _ (map_add _ w w').symm))))
    | tmul p q =>
      refine (app_comp _ g.evIso.hom _).trans ?_
      refine (congrArg (app g.evIso.hom) ((app_whiskerRight_cmk f.pairHom (evMor T.context)
        (tensorHom₂ α.iso.homIso.hom α.iso.homIso.hom) _
        (tmk f.context.hom f.context.hom p q)).trans
          (congrArg₂ (fun u v => cmk g.pairHom (evMor T.context) (evElt T.context u) v)
            (α.app_iso y m x).symm (app_pairMap α.iso.homIso.hom p q)))).trans ?_
      refine (g.app_evIso _ m _ _ _).trans (Eq.trans ?_ (f.app_evIso y m x p q).symm)
      rw [unitPairing_equivalenceIso, unitPairing_equivalenceIso]

end Canon.StellarHom
