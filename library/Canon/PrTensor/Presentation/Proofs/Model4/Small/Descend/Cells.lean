import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Comparisons
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.HoCat
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Diagram

/-!
# Cells along maps of n-uple simplicial spaces of different universes

A natural family of maps of two universes carries equivalences of objects, composites, invertible
arrows and commuting squares to ones of the target, induces a functor of homotopy categories, and
carries symmetric families of monoidal products to such families.

## Main results

* `BraidedDualizability.BrTensModel.Small.UTrans.isEquivalentObj`
* `BraidedDualizability.BrTensModel.Small.UTrans.hoFunctor`
* `BraidedDualizability.BrTensModel.Small.UTrans.isSymmetricTensorFamily`
-/

universe a b u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

open TensorCat (IsCompositeArrow IsUnitObj IsSymmetricTensorFamily)
open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare IsSymmetricProduct)

namespace BraidedDualizability.BrTensModel.Small

/-- The relation of labelled products only depends on the labels. -/
theorem isSymmetricProduct_congr {W V V₃ : Type*} [Category W] [Category V] [Category V₃]
    {Φ₁ Φ₂ : W ⥤ V} {Φ₃ : W ⥤ V₃} {σ : W ⥤ W} {h₁ : ∀ p : W, Φ₁.obj (σ.obj p) = Φ₂.obj p}
    {h₂ : ∀ p : W, Φ₂.obj (σ.obj p) = Φ₁.obj p} {h₃ : ∀ p : W, Φ₃.obj (σ.obj p) = Φ₃.obj p}
    {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T} {F G F' G' : T → V}
    {K K' : T → V₃} (hF : ∀ τ, F τ = F' τ) (hG : ∀ τ, G τ = G' τ) (hK : ∀ τ, K τ = K' τ)
    {Fm : ∀ {τ τ' : T}, S τ τ' → (F τ ⟶ F τ')} {Gm : ∀ {τ τ' : T}, S τ τ' → (G τ ⟶ G τ')}
    {Km : ∀ {τ τ' : T}, S τ τ' → (K τ ⟶ K τ')} {Fb : ∀ β : B, G (l β) ⟶ F (r β)}
    {Gb : ∀ β : B, F (l β) ⟶ G (r β)} {Kb : ∀ β : B, K (l β) ⟶ K (r β)}
    {Fm' : ∀ {τ τ' : T}, S τ τ' → (F' τ ⟶ F' τ')}
    {Gm' : ∀ {τ τ' : T}, S τ τ' → (G' τ ⟶ G' τ')}
    {Km' : ∀ {τ τ' : T}, S τ τ' → (K' τ ⟶ K' τ')} {Fb' : ∀ β : B, G' (l β) ⟶ F' (r β)}
    {Gb' : ∀ β : B, F' (l β) ⟶ G' (r β)} {Kb' : ∀ β : B, K' (l β) ⟶ K' (r β)}
    (hFm : ∀ τ τ' (s : S τ τ'), HEq (Fm s) (Fm' s)) (hGm : ∀ τ τ' (s : S τ τ'), HEq (Gm s) (Gm' s))
    (hKm : ∀ τ τ' (s : S τ τ'), HEq (Km s) (Km' s)) (hFb : ∀ β, HEq (Fb β) (Fb' β))
    (hGb : ∀ β, HEq (Gb β) (Gb' β)) (hKb : ∀ β, HEq (Kb β) (Kb' β))
    (h : IsSymmetricProduct Φ₁ Φ₂ Φ₃ σ h₁ h₂ h₃ l r F G K Fm Gm Km Fb Gb Kb) :
    IsSymmetricProduct Φ₁ Φ₂ Φ₃ σ h₁ h₂ h₃ l r F' G' K' Fm' Gm' Km' Fb' Gb' Kb' := by
  obtain rfl := funext hF
  obtain rfl := funext hG
  obtain rfl := funext hK
  simp only [heq_eq_eq] at hFm hGm hKm hFb hGb hKb
  obtain ⟨t, α, β, γ, hs, hb⟩ := h
  exact ⟨t, α, β, γ, fun s => by simpa [hFm, hGm, hKm] using hs s,
    fun i => by simpa [hFb, hGb, hKb] using hb i⟩

namespace UTrans

/-- A family carries equivalent objects to equivalent objects. -/
theorem isEquivalentObj : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{a} n}
    {Y : NUpleSimplicialSpace.{b} n} (T : UTrans X Y) {x y : X.Obj} {x₁ y₁ : Y.Obj},
    T.obj x = x₁ → T.obj y = y₁ → IsEquivalentObj X x y → IsEquivalentObj Y x₁ y₁
  | 0, _, _, T, _, _, _, _, hx, hy, h => (T.app _).π₀_mk_eq hx hy h
  | n + 1, X, Y, T, x, y, x₁, y₁, hx, hy, ⟨w, w', ⟨t, e₁, e₂, e₃⟩, ⟨t', d₁, d₂, d₃⟩⟩ => by
    let F : ∀ {a c : X.Obj} {a₁ c₁ : Y.Obj}, T.obj a = a₁ → T.obj c = c₁ →
        Quot (IsEquivalentObj (X.homSpace a c)) → Quot (IsEquivalentObj (Y.homSpace a₁ c₁)) :=
      fun ha hc => Quot.map (T.homSpace ha hc).obj fun _ _ h =>
        isEquivalentObj (T.homSpace ha hc) rfl rfl h
    refine ⟨F hx hy w, F hy hx w', ⟨(T.compSpace hx hy hx).obj t, ?_, ?_, ?_⟩,
      ⟨(T.compSpace hy hx hy).obj t', ?_, ?_, ?_⟩⟩
    · exact (congrArg (Quot.mk _) (obj_objMap (T.commutes_compFirst hx hy hx) t)).symm.trans
        (congrArg (F hx hy) e₁)
    · exact (congrArg (Quot.mk _) (obj_objMap (T.commutes_compSecond hx hy hx) t)).symm.trans
        (congrArg (F hy hx) e₂)
    · exact (congrArg (Quot.mk _) (obj_objMap (T.commutes_compComposite hx hy hx) t)).symm.trans
        ((congrArg (F hx hx) e₃).trans (congrArg (Quot.mk _) (T.obj_idHom hx)))
    · exact (congrArg (Quot.mk _) (obj_objMap (T.commutes_compFirst hy hx hy) t')).symm.trans
        (congrArg (F hy hx) d₁)
    · exact (congrArg (Quot.mk _) (obj_objMap (T.commutes_compSecond hy hx hy) t')).symm.trans
        (congrArg (F hx hy) d₂)
    · exact (congrArg (Quot.mk _) (obj_objMap (T.commutes_compComposite hy hx hy) t')).symm.trans
        ((congrArg (F hy hy) d₃).trans (congrArg (Quot.mk _) (T.obj_idHom hy)))

section Arrows

variable {n : ℕ} {X : NUpleSimplicialSpace.{a} (n + 1)} {Y : NUpleSimplicialSpace.{b} (n + 1)}
  (T : UTrans X Y) {x y z w : X.Obj} {x₁ y₁ z₁ w₁ : Y.Obj}

/-- A family carries composites to composites. -/
theorem isCompositeArrow (hx : T.obj x = x₁) (hy : T.obj y = y₁) (hz : T.obj z = z₁)
    {f : (X.homSpace x y).Obj} {g : (X.homSpace y z).Obj} {h : (X.homSpace x z).Obj}
    {f₁ : (Y.homSpace x₁ y₁).Obj} {g₁ : (Y.homSpace y₁ z₁).Obj} {h₁ : (Y.homSpace x₁ z₁).Obj}
    (hf : (T.homSpace hx hy).obj f = f₁) (hg : (T.homSpace hy hz).obj g = g₁)
    (hh : (T.homSpace hx hz).obj h = h₁) (H : IsCompositeArrow X f g h) :
    IsCompositeArrow Y f₁ g₁ h₁ := by
  obtain ⟨t, e₁, e₂, e₃⟩ := H
  exact ⟨(T.compSpace hx hy hz).obj t,
    (T.homSpace hx hy).isEquivalentObj (obj_objMap (T.commutes_compFirst hx hy hz) t) hf e₁,
    (T.homSpace hy hz).isEquivalentObj (obj_objMap (T.commutes_compSecond hx hy hz) t) hg e₂,
    (T.homSpace hx hz).isEquivalentObj (obj_objMap (T.commutes_compComposite hx hy hz) t) hh e₃⟩

/-- A family carries invertible arrows to invertible arrows. -/
theorem isInvertibleArrow (hx : T.obj x = x₁) (hy : T.obj y = y₁) {f : (X.homSpace x y).Obj}
    {f₁ : (Y.homSpace x₁ y₁).Obj} (hf : (T.homSpace hx hy).obj f = f₁)
    (H : IsInvertibleArrow X f) : IsInvertibleArrow Y f₁ := by
  obtain ⟨g, h, h'⟩ := H
  exact ⟨(T.homSpace hy hx).obj g, T.isCompositeArrow hx hy hx hf rfl (T.obj_idHom hx) h,
    T.isCompositeArrow hy hx hy rfl hf (T.obj_idHom hy) h'⟩

/-- A family carries commuting squares to commuting squares. -/
theorem isCommutingSquare (hx : T.obj x = x₁) (hy : T.obj y = y₁) (hz : T.obj z = z₁)
    (hw : T.obj w = w₁) {f : (X.homSpace x y).Obj} {g : (X.homSpace y w).Obj}
    {f' : (X.homSpace x z).Obj} {g' : (X.homSpace z w).Obj} {f₁ : (Y.homSpace x₁ y₁).Obj}
    {g₁ : (Y.homSpace y₁ w₁).Obj} {f₁' : (Y.homSpace x₁ z₁).Obj}
    {g₁' : (Y.homSpace z₁ w₁).Obj} (hf : (T.homSpace hx hy).obj f = f₁)
    (hg : (T.homSpace hy hw).obj g = g₁) (hf' : (T.homSpace hx hz).obj f' = f₁')
    (hg' : (T.homSpace hz hw).obj g' = g₁') (H : IsCommutingSquare X f g f' g') :
    IsCommutingSquare Y f₁ g₁ f₁' g₁' := by
  obtain ⟨h, h₁, h₂⟩ := H
  exact ⟨(T.homSpace hx hw).obj h, T.isCompositeArrow hx hy hw hf hg rfl h₁,
    T.isCompositeArrow hx hz hw hf' hg' rfl h₂⟩

end Arrows

section HoCat

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{a} (n + 1)}
  {Y Y' : NUpleSimplicialSpace.{b} (n + 1)}

/-- The functor of homotopy categories of a family. -/
noncomputable def hoFunctor (T : UTrans X Y) : hoCat X ⥤ hoCat Y :=
  hoCat.lift (fun x => hoCat.mk (T.obj x))
    (fun x y => Quot.lift (fun f => hoCat.homMk ((T.homSpace (x := x) (y := y) rfl rfl).obj f))
      fun _ _ h => hoCat.homMk_eq_of_isEquivalentObj
        ((T.homSpace rfl rfl).isEquivalentObj rfl rfl h))
    (fun x => (congrArg hoCat.homMk (T.obj_idHom rfl)).trans (hoCat.homMk_idHom _))
    fun x y z t => by
      refine (congrArg₂ (fun f g => hoCat.homMk f ≫ hoCat.homMk g)
        (obj_objMap (T.commutes_compFirst rfl rfl rfl) t)
        (obj_objMap (T.commutes_compSecond rfl rfl rfl) t)).trans ?_
      exact (hoCat.homMk_comp _).trans
        (congrArg hoCat.homMk (obj_objMap (T.commutes_compComposite rfl rfl rfl) t)).symm

/-- The functor of a family sends the class of an arrow to the class of its image. -/
theorem hoFunctor_map_homMk (T : UTrans X Y) {x y : X.Obj} {x₁ y₁ : Y.Obj} (hx : T.obj x = x₁)
    (hy : T.obj y = y₁) (f : (X.homSpace x y).Obj) :
    HEq (T.hoFunctor.map (hoCat.homMk f)) (hoCat.homMk ((T.homSpace hx hy).obj f)) := by
  subst hx hy
  exact heq_of_eq (hoCat.lift_map_homMk _ _ _ _ f)

/-- The functors of families commute with the functors of maps that the families commute
with. -/
theorem Commutes.hoFunctor {S : UTrans X Y} {T : UTrans X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.Commutes T f g) : hoCat.map f ⋙ T.hoFunctor = S.hoFunctor ⋙ hoCat.map g := by
  refine hoCat.functor_ext (fun x => congrArg hoCat.mk (obj_objMap h x)) fun x y c => ?_
  refine ((heq_of_eq (congrArg T.hoFunctor.map (hoCat.map_map_homMk f c))).trans
    (T.hoFunctor_map_homMk (obj_objMap h x) (obj_objMap h y) _)).trans (heq_of_eq ?_)
  refine Eq.trans ?_ ((congrArg (hoCat.map g).map
    (eq_of_heq (S.hoFunctor_map_homMk rfl rfl c))).trans (hoCat.map_map_homMk g _)).symm
  exact congrArg hoCat.homMk (obj_objMap (h.homSpaceMap rfl rfl _ _) c)

end HoCat

section Gamma

variable {n : ℕ}

/-- A family over `Γ` carries unit objects to unit objects. -/
theorem isUnitObj {A : SegalGamma ⥤ NUpleSimplicialSpace.{a} n}
    {A₁ : SegalGamma ⥤ NUpleSimplicialSpace.{b} n} (U : ∀ m, UTrans (A.obj m) (A₁.obj m))
    (hU : ∀ {m m'} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (A₁.map φ))
    (hA₁ : IsSymmetricMonoidal A₁) {m : SegalGamma} {x : (A.obj m).Obj}
    (h : IsUnitObj A x) : IsUnitObj A₁ ((U m).obj x) := by
  obtain ⟨-, e, he⟩ := h
  exact ⟨hA₁, (U _).obj e, (U m).isEquivalentObj (obj_objMap (hU _) e) rfl he⟩

/-- A family over `Γ` carries symmetric families of monoidal products to such families. -/
theorem isSymmetricTensorFamily {A : SegalGamma ⥤ NUpleSimplicialSpace.{a} (n + 1)}
    {A₁ : SegalGamma ⥤ NUpleSimplicialSpace.{b} (n + 1)} (U : ∀ m, UTrans (A.obj m) (A₁.obj m))
    (hU : ∀ {m m'} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (A₁.map φ))
    (hA₁ : IsSymmetricMonoidal A₁) {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}
    {F G K : T → (A.obj (1 : ℕ)).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
    {Fb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
    {Gb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
    {Kb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}
    {F₁ G₁ K₁ : T → (A₁.obj (1 : ℕ)).Obj}
    {Fm₁ : ∀ {τ τ' : T}, S τ τ' → ((A₁.obj (1 : ℕ)).homSpace (F₁ τ) (F₁ τ')).Obj}
    {Gm₁ : ∀ {τ τ' : T}, S τ τ' → ((A₁.obj (1 : ℕ)).homSpace (G₁ τ) (G₁ τ')).Obj}
    {Km₁ : ∀ {τ τ' : T}, S τ τ' → ((A₁.obj (1 : ℕ)).homSpace (K₁ τ) (K₁ τ')).Obj}
    {Fb₁ : ∀ β : B, ((A₁.obj (1 : ℕ)).homSpace (G₁ (l β)) (F₁ (r β))).Obj}
    {Gb₁ : ∀ β : B, ((A₁.obj (1 : ℕ)).homSpace (F₁ (l β)) (G₁ (r β))).Obj}
    {Kb₁ : ∀ β : B, ((A₁.obj (1 : ℕ)).homSpace (K₁ (l β)) (K₁ (r β))).Obj}
    (hF : ∀ τ, (U _).obj (F τ) = F₁ τ) (hG : ∀ τ, (U _).obj (G τ) = G₁ τ)
    (hK : ∀ τ, (U _).obj (K τ) = K₁ τ)
    (hm : ∀ τ τ' (s : S τ τ'), ((U _).homSpace (hF τ) (hF τ')).obj (Fm s) = Fm₁ s ∧
      ((U _).homSpace (hG τ) (hG τ')).obj (Gm s) = Gm₁ s ∧
        ((U _).homSpace (hK τ) (hK τ')).obj (Km s) = Km₁ s)
    (hb : ∀ β, ((U _).homSpace (hG (l β)) (hF (r β))).obj (Fb β) = Fb₁ β ∧
      ((U _).homSpace (hF (l β)) (hG (r β))).obj (Gb β) = Gb₁ β ∧
        ((U _).homSpace (hK (l β)) (hK (r β))).obj (Kb β) = Kb₁ β)
    (h : IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb) :
    IsSymmetricTensorFamily A₁ l r F₁ G₁ K₁ Fm₁ Gm₁ Km₁ Fb₁ Gb₁ Kb₁ := by
  refine ⟨hA₁, isSymmetricProduct_congr (fun τ => congrArg hoCat.mk (hF τ))
    (fun τ => congrArg hoCat.mk (hG τ)) (fun τ => congrArg hoCat.mk (hK τ)) ?_ ?_ ?_ ?_ ?_ ?_
    (isSymmetricProduct_map (U _).hoFunctor (U _).hoFunctor (U _).hoFunctor (hU _).hoFunctor
      (hU _).hoFunctor (hU _).hoFunctor (hU _).hoFunctor h.2)⟩
  all_goals intros
  · exact ((U _).hoFunctor_map_homMk _ _ _).trans (heq_of_eq (congrArg hoCat.homMk (hm _ _ _).1))
  · exact ((U _).hoFunctor_map_homMk _ _ _).trans (heq_of_eq (congrArg hoCat.homMk (hm _ _ _).2.1))
  · exact ((U _).hoFunctor_map_homMk _ _ _).trans (heq_of_eq (congrArg hoCat.homMk (hm _ _ _).2.2))
  · exact ((U _).hoFunctor_map_homMk _ _ _).trans (heq_of_eq (congrArg hoCat.homMk (hb _).1))
  · exact ((U _).hoFunctor_map_homMk _ _ _).trans (heq_of_eq (congrArg hoCat.homMk (hb _).2.1))
  · exact ((U _).hoFunctor_map_homMk _ _ _).trans (heq_of_eq (congrArg hoCat.homMk (hb _).2.2))

end Gamma

end UTrans

end BraidedDualizability.BrTensModel.Small
