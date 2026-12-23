import Canon.Published2.SegalGamma.Skeleton

/-!
# Tests of the isomorphism of the two skeletons of the category of finite pointed sets
-/

namespace Published2.SegalGamma

open CategoryTheory HigherCat InfinityCat

universe u

/-- The equivalence sends `⟨m⟩ = {0, …, m}` to `{*, 1, …, m}`. -/
theorem skeletonEquivalence_obj (m : ℕ) :
    skeletonEquivalence.{u}.functor.obj m = FinPtd.of m :=
  rfl

/-- The inverse sends `{*, 1, …, m}` to `⟨m⟩`. -/
theorem skeletonEquivalence_inverse_obj (m : FinPtd.{u}) :
    skeletonEquivalence.{u}.inverse.obj m = (m.card : ℕ) :=
  rfl

/-- The image of `f` sends an element to the base point exactly when `f` does. -/
theorem skeletonEquivalence_map_eq_none_iff {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (i : Fin m) :
    (skeletonEquivalence.{u}.functor.map f : Fin m → Option (Fin k)) i = none ↔
      f.hom.toFun i.succ = 0 := by
  change (if h : f.hom.toFun i.succ = 0 then none
    else some ((f.hom.toFun i.succ).pred h)) = none ↔ _
  split <;> simp [*]

/-- The image of `f` sends the element `i` to the element `j` exactly when `f` does. -/
theorem skeletonEquivalence_map_eq_some_iff {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (i : Fin m) (j : Fin k) :
    (skeletonEquivalence.{u}.functor.map f : Fin m → Option (Fin k)) i = some j ↔
      f.hom.toFun i.succ = j.succ := by
  change (if h : f.hom.toFun i.succ = 0 then none
    else some ((f.hom.toFun i.succ).pred h)) = some j ↔ _
  split
  · rename_i h
    exact ⟨fun h' => (nomatch h'), fun h' => absurd (h'.symm.trans h) (Fin.succ_ne_zero j)⟩
  · rename_i h
    exact (Option.some_inj).trans (Fin.pred_eq_iff_eq_succ h)

/-- The image of a pointed map under the inverse sends the base point to the base point. -/
theorem skeletonEquivalence_inverse_map_zero {m k : ℕ} (α : FinPtd.of.{u} m ⟶ FinPtd.of k) :
    (skeletonEquivalence.{u}.inverse.map α).hom.toFun 0 = 0 :=
  rfl

/-- The image of a pointed map under the inverse sends an element that goes to the base point to the
base point. -/
theorem skeletonEquivalence_inverse_map_of_none {m k : ℕ} (α : FinPtd.of.{u} m ⟶ FinPtd.of k)
    (i : Fin m) (h : α i = none) :
    (skeletonEquivalence.{u}.inverse.map α).hom.toFun i.succ = (0 : Fin (k + 1)) :=
  congrArg (fun o : Option (Fin k) => o.elim 0 Fin.succ) h

/-- The image of a pointed map under the inverse sends `i` to `j` if the map does. -/
theorem skeletonEquivalence_inverse_map_of_some {m k : ℕ} (α : FinPtd.of.{u} m ⟶ FinPtd.of k)
    (i : Fin m) (j : Fin k) (h : α i = some j) :
    (skeletonEquivalence.{u}.inverse.map α).hom.toFun i.succ = j.succ :=
  congrArg (fun o : Option (Fin k) => o.elim 0 Fin.succ) h

/-- The equivalence is an isomorphism of categories: the functor followed by its inverse is the
identity functor of `Γ`. -/
theorem skeletonEquivalence_functor_comp_inverse :
    skeletonEquivalence.{u}.functor ⋙ skeletonEquivalence.{u}.inverse = 𝟭 SegalGamma :=
  FinPtd.ofGamma_comp_toGamma

/-- The equivalence is an isomorphism of categories: the inverse followed by the functor is the
identity functor of the category of the pointed sets `{*, 1, …, m}`. -/
theorem skeletonEquivalence_inverse_comp_functor :
    skeletonEquivalence.{u}.inverse ⋙ skeletonEquivalence.{u}.functor = 𝟭 FinPtd.{u} :=
  FinPtd.toGamma_comp_ofGamma

/-- The unit of the equivalence consists of identity maps. -/
theorem skeletonEquivalence_unitIso_hom_app (m : SegalGamma) :
    skeletonEquivalence.{u}.unitIso.hom.app m = 𝟙 m :=
  eqToHom_app FinPtd.ofGamma_comp_toGamma.symm m

/-- The counit of the equivalence consists of identity maps. -/
theorem skeletonEquivalence_counitIso_hom_app (m : FinPtd.{u}) :
    skeletonEquivalence.{u}.counitIso.hom.app m = 𝟙 m :=
  eqToHom_app FinPtd.toGamma_comp_ofGamma m

/-- The Segal morphism `γ_β` of `Γ`, which keeps the element `β` and sends all others to the base
point, goes to the pointed map `ρ^β` with this property. -/
theorem skeletonEquivalence_map_segalMorphism (m : ℕ) (β : Fin m) :
    skeletonEquivalence.{u}.functor.map (SegalGamma.segalMorphism m β) = FinPtd.rho.{u} m β :=
  FinPtd.ofGamma_map_segalMorphism m β

/-- The Segal morphism from `⟨2⟩` to `⟨1⟩` that keeps the element `1` goes to a pointed map that
keeps the first element. -/
theorem skeletonEquivalence_map_segalMorphism_two_zero :
    skeletonEquivalence.{0}.functor.map (SegalGamma.segalMorphism 2 0) (0 : Fin 2) =
      some (0 : Fin 1) :=
  (skeletonEquivalence_map_eq_some_iff _ _ _).2 rfl

/-- The pointed map from `{*, 1, 2}` to `{*, 1}` that keeps the first element comes from a pointed
map that sends the element `1` of `⟨2⟩` to the element `1` of `⟨1⟩`. -/
theorem skeletonEquivalence_inverse_map_rho_two_zero :
    (skeletonEquivalence.{0}.inverse.map (FinPtd.rho 2 0)).hom.toFun (1 : Fin 3) = (1 : Fin 2) :=
  rfl

end Published2.SegalGamma
