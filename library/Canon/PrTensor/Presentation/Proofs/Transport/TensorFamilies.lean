import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Comparisons
import Canon.PrTensor.Presentation.Proofs.Transport.NamedEnds

/-!
# Families of products along maps of functors on Segal's category

Families of labelled monoidal products and unit objects go along a map of functors on Segal's
category, and levelwise trivial fibrations reflect them.

## Main results

* `isSymmetricTensorFamily_objMap`, `isSymmetricTensorFamily_of_objMap` and their `_named` twins.
* `isUnitObj_objMap`, `isUnitObj_of_objMap`
-/

universe w v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat (IsSymmetricTensorFamily IsUnitObj foldMorphism swapMorphism)
open TensorCat.TCPresentation (IsSymmetricProduct)

namespace BraidedDualizability.Transport

section Tensor

/-- A levelwise trivial fibration induces full and faithful functors of the homotopy categories
of complete Segal spaces. -/
theorem full_and_faithful_hoCat_map {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 1)} {f : X ⟶ Y}
    (hf : IsLevelTrivialFibration f) (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) : (hoCat.map f).Full ∧ (hoCat.map f).Faithful := by
  refine ⟨⟨fun {p q} φ => ?_⟩, ⟨fun {p q} φ ψ e => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice φ
    obtain ⟨a, ha⟩ := (hf.homSpaceMap x y).exists_objMap_eq b
    exact ⟨hoCat.homMk a, (hoCat.map_map_homMk f a).trans (congrArg hoCat.homMk ha)⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice φ
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice ψ
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at e
    exact hoCat.homMk_eq_of_isEquivalentObj ((hf.homSpaceMap x y).isEquivalentObj_of_map
      (BraidedDualizability.isEquivalentObj_of_homMk_eq hY e))

section Product

variable {W V V₃ W' V' V₃' : Type*} [Category W] [Category V] [Category V₃] [Category W']
  [Category V'] [Category V₃'] {Φ₁ Φ₂ : W ⥤ V} {Φ₃ : W ⥤ V₃} {σ : W ⥤ W}
  {h₁ : ∀ p : W, Φ₁.obj (σ.obj p) = Φ₂.obj p} {h₂ : ∀ p : W, Φ₂.obj (σ.obj p) = Φ₁.obj p}
  {h₃ : ∀ p : W, Φ₃.obj (σ.obj p) = Φ₃.obj p}
  {Ψ₁ Ψ₂ : W' ⥤ V'} {Ψ₃ : W' ⥤ V₃'} {σ' : W' ⥤ W'}
  {k₁ : ∀ p : W', Ψ₁.obj (σ'.obj p) = Ψ₂.obj p} {k₂ : ∀ p : W', Ψ₂.obj (σ'.obj p) = Ψ₁.obj p}
  {k₃ : ∀ p : W', Ψ₃.obj (σ'.obj p) = Ψ₃.obj p}
  {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T} {F G : T → V} {K : T → V₃}
  {Fm : ∀ {τ τ' : T}, S τ τ' → (F τ ⟶ F τ')} {Gm : ∀ {τ τ' : T}, S τ τ' → (G τ ⟶ G τ')}
  {Km : ∀ {τ τ' : T}, S τ τ' → (K τ ⟶ K τ')} {Fb : ∀ β : B, G (l β) ⟶ F (r β)}
  {Gb : ∀ β : B, F (l β) ⟶ G (r β)} {Kb : ∀ β : B, K (l β) ⟶ K (r β)}

/-- Full and faithful functors that commute with the data and are surjective on the objects of
the space of pairs reflect the relation of labelled products. -/
theorem isSymmetricProduct_of_map (A : W ⥤ W') (Q : V ⥤ V') (Q₃ : V₃ ⥤ V₃') [A.Full] [A.Faithful]
    [Q.Full] [Q.Faithful] [Q₃.Full] [Q₃.Faithful] (hA : ∀ w', ∃ w, A.obj w = w')
    (e₁ : Φ₁ ⋙ Q = A ⋙ Ψ₁) (e₂ : Φ₂ ⋙ Q = A ⋙ Ψ₂) (e₃ : Φ₃ ⋙ Q₃ = A ⋙ Ψ₃)
    (eσ : σ ⋙ A = A ⋙ σ')
    (h : IsSymmetricProduct Ψ₁ Ψ₂ Ψ₃ σ' k₁ k₂ k₃ l r (fun τ => Q.obj (F τ))
      (fun τ => Q.obj (G τ)) (fun τ => Q₃.obj (K τ)) (fun s => Q.map (Fm s))
      (fun s => Q.map (Gm s)) (fun s => Q₃.map (Km s)) (fun β => Q.map (Fb β))
      (fun β => Q.map (Gb β)) (fun β => Q₃.map (Kb β))) :
    IsSymmetricProduct Φ₁ Φ₂ Φ₃ σ h₁ h₂ h₃ l r F G K Fm Gm Km Fb Gb Kb := by
  obtain ⟨t', a', b', c', hs, hb⟩ := h
  choose t ht using fun τ => hA (t' τ)
  obtain rfl : t' = fun τ => A.obj (t τ) := funext fun τ => (ht τ).symm
  let o₁ := fun p : W => Functor.congr_obj e₁ p
  let o₂ := fun p : W => Functor.congr_obj e₂ p
  let o₃ := fun p : W => Functor.congr_obj e₃ p
  refine ⟨t, fun τ => Q.preimageIso (eqToIso (o₁ (t τ)) ≪≫ a' τ),
    fun τ => Q.preimageIso (eqToIso (o₂ (t τ)) ≪≫ b' τ),
    fun τ => Q₃.preimageIso (eqToIso (o₃ (t τ)) ≪≫ c' τ), fun {τ τ'} s => ?_, fun β => ?_⟩
  · obtain ⟨u, q₁, q₂, q₃⟩ := hs s
    have m₁ := Functor.congr_hom e₁ (A.preimage u)
    have m₂ := Functor.congr_hom e₂ (A.preimage u)
    have m₃ := Functor.congr_hom e₃ (A.preimage u)
    simp only [Functor.comp_map, Functor.map_preimage] at m₁ m₂ m₃
    refine ⟨A.preimage u, Q.map_injective ?_, Q.map_injective ?_, Q₃.map_injective ?_⟩
    · simp [m₁, q₁]
    · simp [m₂, q₂]
    · simp [m₃, q₃]
  · obtain ⟨u, q₁, q₂, q₃⟩ := hb β
    let e := A.preimage (eqToHom (Functor.congr_obj eσ (t (l β))) ≫ u)
    have m₁ := Functor.congr_hom e₁ e
    have m₂ := Functor.congr_hom e₂ e
    have m₃ := Functor.congr_hom e₃ e
    simp only [Functor.comp_map, Functor.map_preimage, e] at m₁ m₂ m₃
    refine ⟨e, Q.map_injective ?_, Q.map_injective ?_, Q₃.map_injective ?_⟩
    · simp [e, m₁, q₁, eqToHom_map]
    · simp [e, m₂, q₂, eqToHom_map]
    · simp [e, m₃, q₃, eqToHom_map]

/-- The relation of labelled products depends only on the values of the labels. -/
theorem isSymmetricProduct_congr {Fm' : ∀ {τ τ' : T}, S τ τ' → (F τ ⟶ F τ')}
    {Gm' : ∀ {τ τ' : T}, S τ τ' → (G τ ⟶ G τ')} {Km' : ∀ {τ τ' : T}, S τ τ' → (K τ ⟶ K τ')}
    {Fb' : ∀ β : B, G (l β) ⟶ F (r β)} {Gb' : ∀ β : B, F (l β) ⟶ G (r β)}
    {Kb' : ∀ β : B, K (l β) ⟶ K (r β)} (hFm : ∀ {τ τ' : T} (s : S τ τ'), Fm s = Fm' s)
    (hGm : ∀ {τ τ' : T} (s : S τ τ'), Gm s = Gm' s) (hKm : ∀ {τ τ' : T} (s : S τ τ'), Km s = Km' s)
    (hFb : ∀ β, Fb β = Fb' β) (hGb : ∀ β, Gb β = Gb' β) (hKb : ∀ β, Kb β = Kb' β)
    (h : IsSymmetricProduct Φ₁ Φ₂ Φ₃ σ h₁ h₂ h₃ l r F G K Fm Gm Km Fb Gb Kb) :
    IsSymmetricProduct Φ₁ Φ₂ Φ₃ σ h₁ h₂ h₃ l r F G K Fm' Gm' Km' Fb' Gb' Kb' := by
  obtain ⟨t, a, b, c, hs, hb⟩ := h
  refine ⟨t, a, b, c, fun s => ?_, fun β => ?_⟩
  · simp only [← hFm, ← hGm, ← hKm]
    exact hs s
  · rw [← hFb, ← hGb, ← hKb]
    exact hb β

end Product

variable {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)} (φ : A ⟶ A')
  {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}
  {F G K : T → (A.obj (1 : ℕ)).Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
  {Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
  {Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
  {Fb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
  {Gb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
  {Kb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}
  {F' G' K' : T → (A'.obj (1 : ℕ)).Obj}
  {Fm' : ∀ {τ τ' : T}, S τ τ' → ((A'.obj (1 : ℕ)).homSpace (F' τ) (F' τ')).Obj}
  {Gm' : ∀ {τ τ' : T}, S τ τ' → ((A'.obj (1 : ℕ)).homSpace (G' τ) (G' τ')).Obj}
  {Km' : ∀ {τ τ' : T}, S τ τ' → ((A'.obj (1 : ℕ)).homSpace (K' τ) (K' τ')).Obj}
  {Fb' : ∀ β : B, ((A'.obj (1 : ℕ)).homSpace (G' (l β)) (F' (r β))).Obj}
  {Gb' : ∀ β : B, ((A'.obj (1 : ℕ)).homSpace (F' (l β)) (G' (r β))).Obj}
  {Kb' : ∀ β : B, ((A'.obj (1 : ℕ)).homSpace (K' (l β)) (K' (r β))).Obj}
  (hF : ∀ τ, objMap (φ.app (1 : ℕ)) (F τ) = F' τ) (hG : ∀ τ, objMap (φ.app (1 : ℕ)) (G τ) = G' τ)
  (hK : ∀ τ, objMap (φ.app (1 : ℕ)) (K τ) = K' τ)
  (hFm : ∀ {τ τ' : T} (s : S τ τ'),
    objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hF τ) (hF τ')) (Fm s) = Fm' s)
  (hGm : ∀ {τ τ' : T} (s : S τ τ'),
    objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hG τ) (hG τ')) (Gm s) = Gm' s)
  (hKm : ∀ {τ τ' : T} (s : S τ τ'),
    objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hK τ) (hK τ')) (Km s) = Km' s)
  (hFb : ∀ β, objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hG (l β)) (hF (r β))) (Fb β) = Fb' β)
  (hGb : ∀ β, objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hF (l β)) (hG (r β))) (Gb β) = Gb' β)
  (hKb : ∀ β, objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hK (l β)) (hK (r β))) (Kb β) = Kb' β)

include hFm hGm hKm hFb hGb hKb

/-- A family of labelled products goes along a map of symmetric monoidal Segal spaces. -/
theorem isSymmetricTensorFamily_objMap (hA' : IsSymmetricMonoidal A')
    (h : IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb) :
    IsSymmetricTensorFamily A' l r F' G' K' Fm' Gm' Km' Fb' Gb' Kb' := by
  obtain rfl : F' = fun τ => objMap (φ.app (1 : ℕ)) (F τ) := funext fun τ => (hF τ).symm
  obtain rfl : G' = fun τ => objMap (φ.app (1 : ℕ)) (G τ) := funext fun τ => (hG τ).symm
  obtain rfl : K' = fun τ => objMap (φ.app (1 : ℕ)) (K τ) := funext fun τ => (hK τ).symm
  refine ⟨hA', ?_⟩
  have e : ∀ {i j : SegalGamma} (g : i ⟶ j),
      hoCat.map (A.map g) ⋙ hoCat.map (φ.app j) = hoCat.map (φ.app i) ⋙ hoCat.map (A'.map g) :=
    fun g => by rw [← hoCat.map_comp, φ.naturality, hoCat.map_comp]
  have := BraidedDualizability.isSymmetricProduct_map (hoCat.map (φ.app (2 : ℕ)))
    (hoCat.map (φ.app (1 : ℕ))) (hoCat.map (φ.app (1 : ℕ))) (e _) (e _) (e _) (e _)
    (k₁ := TensorCat.hoCat_map_swapMorphism_segalMorphism_zero A')
    (k₂ := TensorCat.hoCat_map_swapMorphism_segalMorphism_one A')
    (k₃ := TensorCat.hoCat_map_swapMorphism_foldMorphism A') h.2
  simp only [hoCat.map_map_homMk] at this
  simp only [← hFm, ← hGm, ← hKm, ← hFb, ← hGb, ← hKb]
  exact this

/-- A levelwise trivial fibration of complete symmetric monoidal Segal spaces reflects families
of labelled products. -/
theorem isSymmetricTensorFamily_of_objMap (hA : IsSymmetricMonoidal A)
    (t₁ : IsLevelTrivialFibration (φ.app (1 : ℕ))) (t₂ : IsLevelTrivialFibration (φ.app (2 : ℕ)))
    (c₁ : IsCompleteNFoldSegal (A.obj (1 : ℕ))) (c₂ : IsCompleteNFoldSegal (A.obj (2 : ℕ)))
    (c₁' : IsCompleteNFoldSegal (A'.obj (1 : ℕ))) (c₂' : IsCompleteNFoldSegal (A'.obj (2 : ℕ)))
    (h : IsSymmetricTensorFamily A' l r F' G' K' Fm' Gm' Km' Fb' Gb' Kb') :
    IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb := by
  obtain rfl : F' = fun τ => objMap (φ.app (1 : ℕ)) (F τ) := funext fun τ => (hF τ).symm
  obtain rfl : G' = fun τ => objMap (φ.app (1 : ℕ)) (G τ) := funext fun τ => (hG τ).symm
  obtain rfl : K' = fun τ => objMap (φ.app (1 : ℕ)) (K τ) := funext fun τ => (hK τ).symm
  obtain rfl : @Fm' = fun τ τ' s => objMap (homSpaceMap (φ.app (1 : ℕ)) (F τ) (F τ')) (Fm s) :=
    funext fun τ => funext fun τ' => funext fun s => (hFm s).symm
  obtain rfl : @Gm' = fun τ τ' s => objMap (homSpaceMap (φ.app (1 : ℕ)) (G τ) (G τ')) (Gm s) :=
    funext fun τ => funext fun τ' => funext fun s => (hGm s).symm
  obtain rfl : @Km' = fun τ τ' s => objMap (homSpaceMap (φ.app (1 : ℕ)) (K τ) (K τ')) (Km s) :=
    funext fun τ => funext fun τ' => funext fun s => (hKm s).symm
  obtain rfl : Fb' = fun β => objMap (homSpaceMap (φ.app (1 : ℕ)) (G (l β)) (F (r β))) (Fb β) :=
    funext fun β => (hFb β).symm
  obtain rfl : Gb' = fun β => objMap (homSpaceMap (φ.app (1 : ℕ)) (F (l β)) (G (r β))) (Gb β) :=
    funext fun β => (hGb β).symm
  obtain rfl : Kb' = fun β => objMap (homSpaceMap (φ.app (1 : ℕ)) (K (l β)) (K (r β))) (Kb β) :=
    funext fun β => (hKb β).symm
  refine ⟨hA, ?_⟩
  have e : ∀ {i j : SegalGamma} (g : i ⟶ j),
      hoCat.map (A.map g) ⋙ hoCat.map (φ.app j) = hoCat.map (φ.app i) ⋙ hoCat.map (A'.map g) :=
    fun g => by rw [← hoCat.map_comp, φ.naturality, hoCat.map_comp]
  obtain ⟨_, _⟩ := full_and_faithful_hoCat_map t₁ c₁ c₁'
  obtain ⟨_, _⟩ := full_and_faithful_hoCat_map t₂ c₂ c₂'
  refine isSymmetricProduct_of_map (hoCat.map (φ.app (2 : ℕ))) (hoCat.map (φ.app (1 : ℕ)))
    (hoCat.map (φ.app (1 : ℕ))) (fun w => ?_) (e _) (e _) (e _) (e _)
    (k₁ := TensorCat.hoCat_map_swapMorphism_segalMorphism_zero A')
    (k₂ := TensorCat.hoCat_map_swapMorphism_segalMorphism_one A')
    (k₃ := TensorCat.hoCat_map_swapMorphism_foldMorphism A') ?_
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 w
    obtain ⟨x', rfl⟩ := t₂.exists_objMap_eq x
    exact ⟨hoCat.mk x', rfl⟩
  · exact isSymmetricProduct_congr (fun _ => (hoCat.map_map_homMk _ _).symm)
      (fun _ => (hoCat.map_map_homMk _ _).symm) (fun _ => (hoCat.map_map_homMk _ _).symm)
      (fun _ => (hoCat.map_map_homMk _ _).symm) (fun _ => (hoCat.map_map_homMk _ _).symm)
      (fun _ => (hoCat.map_map_homMk _ _).symm) h.2

end Tensor

section Families

variable {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)} (φ : A ⟶ A')
  {T : Type*} {S : T → T → Type*} {I J K I' J' K' : NUpleSimplicialSpace.{v} (n + 1)}
  {ιF : I ⟶ A.obj (1 : ℕ)} {ιG : J ⟶ A.obj (1 : ℕ)} {ιK : K ⟶ A.obj (1 : ℕ)}
  {ιF' : I' ⟶ A'.obj (1 : ℕ)} {ιG' : J' ⟶ A'.obj (1 : ℕ)} {ιK' : K' ⟶ A'.obj (1 : ℕ)}
  {qF : I ⟶ I'} {qG : J ⟶ J'} {qK : K ⟶ K'}
  (hιF : ιF ≫ φ.app (1 : ℕ) = qF ≫ ιF') (hιG : ιG ≫ φ.app (1 : ℕ) = qG ≫ ιG')
  (hιK : ιK ≫ φ.app (1 : ℕ) = qK ≫ ιK')
  {fF : T → I.Obj} {fG : T → J.Obj} {fK : T → K.Obj}
  {gF : T → I'.Obj} {gG : T → J'.Obj} {gK : T → K'.Obj}
  (eF : ∀ τ, objMap qF (fF τ) = gF τ) (eG : ∀ τ, objMap qG (fG τ) = gG τ)
  (eK : ∀ τ, objMap qK (fK τ) = gK τ)
  {mF : ∀ {τ τ' : T}, S τ τ' → (I.homSpace (fF τ) (fF τ')).Obj}
  {mG : ∀ {τ τ' : T}, S τ τ' → (J.homSpace (fG τ) (fG τ')).Obj}
  {mK : ∀ {τ τ' : T}, S τ τ' → (K.homSpace (fK τ) (fK τ')).Obj}
  {nF : ∀ {τ τ' : T}, S τ τ' → (I'.homSpace (gF τ) (gF τ')).Obj}
  {nG : ∀ {τ τ' : T}, S τ τ' → (J'.homSpace (gG τ) (gG τ')).Obj}
  {nK : ∀ {τ τ' : T}, S τ τ' → (K'.homSpace (gK τ) (gK τ')).Obj}
  (dF : ∀ {τ τ' : T} (s : S τ τ'), objMap (homSpaceMapOfEq qF (eF τ) (eF τ')) (mF s) = nF s)
  (dG : ∀ {τ τ' : T} (s : S τ τ'), objMap (homSpaceMapOfEq qG (eG τ) (eG τ')) (mG s) = nG s)
  (dK : ∀ {τ τ' : T} (s : S τ τ'), objMap (homSpaceMapOfEq qK (eK τ) (eK τ')) (mK s) = nK s)

include hιF hιG hιK dF dG dK

/-- A family of products without symmetry cells goes along a map to named images. -/
theorem isSymmetricTensorFamily_objMap_named (hA' : IsSymmetricMonoidal A')
    (h : IsSymmetricTensorFamily A (B := PEmpty.{w + 1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap ιF (fF τ)) (fun τ => objMap ιG (fG τ)) (fun τ => objMap ιK (fK τ))
      (fun {τ τ'} (s : S τ τ') => objMap (homSpaceMap ιF (fF τ) (fF τ')) (mF s))
      (fun {τ τ'} s => objMap (homSpaceMap ιG (fG τ) (fG τ')) (mG s))
      (fun {τ τ'} s => objMap (homSpaceMap ιK (fK τ) (fK τ')) (mK s))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)) :
    IsSymmetricTensorFamily A' (B := PEmpty.{w + 1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap ιF' (gF τ)) (fun τ => objMap ιG' (gG τ)) (fun τ => objMap ιK' (gK τ))
      (fun {τ τ'} (s : S τ τ') => objMap (homSpaceMap ιF' (gF τ) (gF τ')) (nF s))
      (fun {τ τ'} s => objMap (homSpaceMap ιG' (gG τ) (gG τ')) (nG s))
      (fun {τ τ'} s => objMap (homSpaceMap ιK' (gK τ) (gK τ')) (nK s))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) :=
  isSymmetricTensorFamily_objMap φ (fun τ => objMap_comm_named hιF (eF τ))
    (fun τ => objMap_comm_named hιG (eG τ)) (fun τ => objMap_comm_named hιK (eK τ))
    (fun s => objMap_homSpaceMapOfEq_comm_named hιF _ _ (dF s))
    (fun s => objMap_homSpaceMapOfEq_comm_named hιG _ _ (dG s))
    (fun s => objMap_homSpaceMapOfEq_comm_named hιK _ _ (dK s))
    (fun b => b.elim) (fun b => b.elim) (fun b => b.elim) hA' h

/-- A levelwise trivial fibration reflects such families of products. -/
theorem isSymmetricTensorFamily_of_objMap_named (hA : IsSymmetricMonoidalComplete A)
    (hA' : IsSymmetricMonoidalComplete A') (t₁ : IsLevelTrivialFibration (φ.app (1 : ℕ)))
    (t₂ : IsLevelTrivialFibration (φ.app (2 : ℕ)))
    (h : IsSymmetricTensorFamily A' (B := PEmpty.{w + 1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap ιF' (gF τ)) (fun τ => objMap ιG' (gG τ)) (fun τ => objMap ιK' (gK τ))
      (fun {τ τ'} (s : S τ τ') => objMap (homSpaceMap ιF' (gF τ) (gF τ')) (nF s))
      (fun {τ τ'} s => objMap (homSpaceMap ιG' (gG τ) (gG τ')) (nG s))
      (fun {τ τ'} s => objMap (homSpaceMap ιK' (gK τ) (gK τ')) (nK s))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim)) :
    IsSymmetricTensorFamily A (B := PEmpty.{w + 1}) PEmpty.elim PEmpty.elim
      (fun τ => objMap ιF (fF τ)) (fun τ => objMap ιG (fG τ)) (fun τ => objMap ιK (fK τ))
      (fun {τ τ'} (s : S τ τ') => objMap (homSpaceMap ιF (fF τ) (fF τ')) (mF s))
      (fun {τ τ'} s => objMap (homSpaceMap ιG (fG τ) (fG τ')) (mG s))
      (fun {τ τ'} s => objMap (homSpaceMap ιK (fK τ) (fK τ')) (mK s))
      (fun β => β.elim) (fun β => β.elim) (fun β => β.elim) :=
  isSymmetricTensorFamily_of_objMap φ (fun τ => objMap_comm_named hιF (eF τ))
    (fun τ => objMap_comm_named hιG (eG τ)) (fun τ => objMap_comm_named hιK (eK τ))
    (fun s => objMap_homSpaceMapOfEq_comm_named hιF _ _ (dF s))
    (fun s => objMap_homSpaceMapOfEq_comm_named hιG _ _ (dG s))
    (fun s => objMap_homSpaceMapOfEq_comm_named hιK _ _ (dK s))
    (fun b => b.elim) (fun b => b.elim) (fun b => b.elim)
    hA.1 t₁ t₂ (hA.2 _) (hA.2 _) (hA'.2 _) (hA'.2 _) h

end Families

/-- A unit object goes to a unit object. -/
theorem isUnitObj_objMap {n : ℕ}
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} (φ : A ⟶ A') (hA' : IsSymmetricMonoidal A')
    {m : SegalGamma} {x : (A.obj m).Obj} (h : IsUnitObj A x) :
    IsUnitObj A' (objMap (φ.app m) x) := by
  obtain ⟨e, he⟩ := h.2
  refine ⟨hA', objMap (φ.app (0 : ℕ)) e, ?_⟩
  have e' := congrArg (fun χ => NUpleSimplicialSpace.objMap χ e)
    (φ.naturality (SegalGamma.unitHom m))
  exact Eq.mp (congrArg (fun y => IsEquivalentObj (A'.obj m) y _) e')
    (isEquivalentObj_objMap (φ.app m) he)

/-- A levelwise trivial fibration reflects unit objects. -/
theorem isUnitObj_of_objMap {n : ℕ}
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} (φ : A ⟶ A')
    (hφ : ∀ m, IsLevelTrivialFibration (φ.app m)) (hA : IsSymmetricMonoidal A) {m : SegalGamma}
    {x : (A.obj m).Obj} (h : IsUnitObj A' (NUpleSimplicialSpace.objMap (φ.app m) x)) :
    IsUnitObj A x := by
  obtain ⟨e', he⟩ := h.2
  obtain ⟨e, rfl⟩ := (hφ (0 : ℕ)).exists_objMap_eq e'
  exact ⟨hA, e, ((hφ m).isEquivalentObj_iff
    (congrArg (fun χ => NUpleSimplicialSpace.objMap χ e) (φ.naturality (SegalGamma.unitHom m)))
    rfl).1 he⟩

end BraidedDualizability.Transport
