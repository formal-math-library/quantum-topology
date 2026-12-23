import Canon.AlgebraicTopology.TQFT.Defect.ReshetikhinTuraev
import Canon.AlgebraicTopology.TQFT.Defect.ReshetikhinTuraev.Sanity
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.Defect.ReshetikhinTuraev

/-- `c^ε`: `c⁺ = c`, `c⁻ = cᘁ`. -/
def signedObj (x : FGModuleCat ℚ × ℤˣ) : FGModuleCat ℚ := if x.2 = 1 then x.1 else x.1ᘁ

/-- The underlying vector space of `c^ε`. -/
abbrev W (x : FGModuleCat ℚ × ℤˣ) : Type := signedObj x

/-- Transport along an equality of labels. -/
def castW {x y : FGModuleCat ℚ × ℤˣ} (h : x = y) : W x ≃ₗ[ℚ] W y := by
  subst h
  exact LinearEquiv.refl ℚ _

theorem castW_castW {x y z : FGModuleCat ℚ × ℤˣ} (h : x = y) (h' : y = z) (v : W x) :
    castW h' (castW h v) = castW (h.trans h') v := by
  subst h h'
  rfl

theorem castW_self {x : FGModuleCat ℚ × ℤˣ} (h : x = x) (v : W x) : castW h v = v := rfl

section Perm

variable {ι ι' ι'' : Type}

/-- The permutation of tensor factors along `σ : ι ≃ ι'`, for labels with `b ∘ σ = a`. -/
def perm (a : ι → FGModuleCat ℚ × ℤˣ) (b : ι' → FGModuleCat ℚ × ℤˣ) (σ : ι ≃ ι')
    (h : ∀ i, b (σ i) = a i) : (⨂[ℚ] i, W (a i)) ≃ₗ[ℚ] ⨂[ℚ] j, W (b j) :=
  (PiTensorProduct.reindex ℚ (fun i => W (a i)) σ).trans
    (PiTensorProduct.congr fun j => castW ((h (σ.symm j)).symm.trans
      (congrArg b (σ.apply_symm_apply j))))

theorem perm_tprod (a : ι → FGModuleCat ℚ × ℤˣ) (b : ι' → FGModuleCat ℚ × ℤˣ) (σ : ι ≃ ι')
    (h : ∀ i, b (σ i) = a i) (m : ∀ i, W (a i)) :
    perm a b σ h (PiTensorProduct.tprod ℚ m) = PiTensorProduct.tprod ℚ fun j =>
      castW ((h (σ.symm j)).symm.trans (congrArg b (σ.apply_symm_apply j))) (m (σ.symm j)) := by
  simp only [perm, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    PiTensorProduct.congr_tprod]

theorem perm_ext {a : ι → FGModuleCat ℚ × ℤˣ} {b : ι' → FGModuleCat ℚ × ℤˣ}
    {e e' : (⨂[ℚ] i, W (a i)) ≃ₗ[ℚ] ⨂[ℚ] j, W (b j)}
    (H : ∀ m : ∀ i, W (a i), e (PiTensorProduct.tprod ℚ m) = e' (PiTensorProduct.tprod ℚ m)) :
    e = e' :=
  LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext H))

/-- The permutation action does not depend on how `σ` is presented. -/
theorem perm_congr (a : ι → FGModuleCat ℚ × ℤˣ) (b : ι' → FGModuleCat ℚ × ℤˣ) (σ σ' : ι ≃ ι')
    (h : ∀ i, b (σ i) = a i) (h' : ∀ i, b (σ' i) = a i) (hσ : ∀ i, σ i = σ' i) :
    perm a b σ h = perm a b σ' h' := by
  obtain rfl : σ = σ' := Equiv.ext hσ
  rfl

/-- The identity permutation acts trivially. -/
theorem perm_refl (a : ι → FGModuleCat ℚ × ℤˣ) (h : ∀ i, a (Equiv.refl ι i) = a i) :
    perm a a (Equiv.refl ι) h = LinearEquiv.refl ℚ _ :=
  perm_ext fun m => by rw [perm_tprod]; rfl

/-- A permutation fixing every index acts trivially. -/
theorem perm_eq_refl (a : ι → FGModuleCat ℚ × ℤˣ) (σ : ι ≃ ι) (h : ∀ i, a (σ i) = a i)
    (hσ : ∀ i, σ i = i) : perm a a σ h = LinearEquiv.refl ℚ _ :=
  (perm_congr a a σ (Equiv.refl ι) h (fun _ => rfl) hσ).trans (perm_refl a fun _ => rfl)

/-- The permutation action is functorial. -/
theorem perm_trans (a : ι → FGModuleCat ℚ × ℤˣ) (b : ι' → FGModuleCat ℚ × ℤˣ)
    (c : ι'' → FGModuleCat ℚ × ℤˣ) (σ : ι ≃ ι') (τ : ι' ≃ ι'') (h : ∀ i, b (σ i) = a i)
    (h' : ∀ i, c (τ i) = b i) (h'' : ∀ i, c ((σ.trans τ) i) = a i) :
    perm a c (σ.trans τ) h'' = (perm a b σ h).trans (perm b c τ h') :=
  perm_ext fun m => by
    rw [LinearEquiv.trans_apply, perm_tprod, perm_tprod, perm_tprod]
    congr 1
    funext j
    rw [castW_castW]
    rfl

end Perm

/-- `Unit ⊕ Fin n ≃ Fin (n + 1)`, the first factor going to `0`. -/
def consEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (_ | j) <;> simp
  right_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- `c_t ≅ ⨂ᵢ cᵢ^{εᵢ}` as vector spaces (right bracketing, `c_∅ = ℚ`). -/
def tensorListEquiv : (t : List (FGModuleCat ℚ × ℤˣ)) →
    FGModuleCat.carrier (tensorList (t.map signedObj)) ≃ₗ[ℚ] ⨂[ℚ] i : Fin t.length, W (t.get i)
  | [] => (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | [x] => (PiTensorProduct.subsingletonEquiv (s := fun i : Fin 1 => W ([x].get i)) 0).symm
  | x :: y :: l =>
    ((TensorProduct.congr
        (PiTensorProduct.subsingletonEquiv (s := fun _ : Unit => W x) ()).symm
        (tensorListEquiv (y :: l))).trans
      (PiTensorProduct.tmulEquivDep ℚ
        (fun i : Unit ⊕ Fin (y :: l).length => W (Sum.elim (fun _ => x) (y :: l).get i)))).trans
      (perm _ (x :: y :: l).get (consEquiv _) (by rintro (_ | j) <;> rfl))

/-- `Hom(𝟙, X) ≅ X`, `f ↦ f 1`. -/
def homUnitEquiv (X : FGModuleCat ℚ) : (𝟙_ (FGModuleCat ℚ) ⟶ X) ≃ₗ[ℚ] X where
  toFun f := f.hom.hom (1 : ℚ)
  invFun v := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    simp [ObjectProperty.homMk]
  right_inv v := by
    simp only [ObjectProperty.homMk]
    exact one_smul ℚ v

/-- `F(S_t) = Hom(𝟙, c_t) ≅ ⨂ᵢ cᵢ^{εᵢ}`. -/
def stateEquiv (t : List (FGModuleCat ℚ × ℤˣ)) :
    ReshetikhinTuraev.standardStateSpace ℚ t ≃ₗ[ℚ] ⨂[ℚ] i : Fin t.length, W (t.get i) :=
  (homUnitEquiv (tupleObject t)).trans (tensorListEquiv t)

variable {C : Type*} {S S' S'' : CMarkedSurface C} {t t' t'' : List (C × ℤˣ)}

/-- The ordering of the marked points of a standard sphere `S_t` by the entries of `t`. -/
def pointOrder (h : S.IsStandardSphere t) : S.Point ≃ Fin t.length :=
  Classical.choose (Classical.choose_spec h)

theorem pointOrder_spec (h : S.IsStandardSphere t) (p : S.Point) :
    (S.label p, S.sign p) = t.get (pointOrder h p) :=
  ((Classical.choose_spec (Classical.choose_spec h)).2.2.2.2.2 p).2.1

/-- The permutation `Fin |t| ≃ Fin |t'|` by which `f : S_t → S_t'` moves the marked points. -/
def pointPerm (h : S.IsStandardSphere t) (h' : S'.IsStandardSphere t') (f : S.Equiv S') :
    Fin t.length ≃ Fin t'.length :=
  (pointOrder h).symm.trans (f.pointEquiv.trans (pointOrder h'))

theorem pointPerm_spec (h : S.IsStandardSphere t) (h' : S'.IsStandardSphere t')
    (f : S.Equiv S') (i : Fin t.length) : t'.get (pointPerm h h' f i) = t.get i := by
  have hp := pointOrder_spec h ((pointOrder h).symm i)
  rw [Equiv.apply_symm_apply] at hp
  rw [← hp, pointPerm, Equiv.trans_apply, Equiv.trans_apply, ← pointOrder_spec h',
    f.label_eq, f.sign_eq]

/-- An equivalence fixing every point of `Σ` fixes every marked point. -/
theorem pointEquiv_eq_self (f : S.Equiv S) (hf : ∀ x, f.toHomeomorph x = x) (p : S.Point) :
    f.pointEquiv p = p :=
  S.point_injective (by rw [← f.map_point, hf])

/-- Marked points move compatibly under a composite. -/
theorem pointEquiv_comp (f : S.Equiv S') (g : S'.Equiv S'') (fg : S.Equiv S'')
    (hfg : ∀ x, fg.toHomeomorph x = g.toHomeomorph (f.toHomeomorph x)) (p : S.Point) :
    fg.pointEquiv p = g.pointEquiv (f.pointEquiv p) :=
  S''.point_injective (by rw [← fg.map_point, hfg, f.map_point, g.map_point])

/-- The RT state-space functor on equivalences of standard marked spheres for the trivial modular
category `Vect_ℚ^fd`: `F(f)` permutes the tensor factors of `Hom(𝟙, c_t) ≅ ⨂ᵢ cᵢ^{εᵢ}` as `f`
permutes the marked points (the braiding of `Vect` is the flip, the twist trivial).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.2, prose
  (after eq. (4.2)); `C = Vect_ℚ^fd`, the trivial modular category. -/
def vectSphereFunctor : ReshetikhinTuraev.StandardSphereFunctor ℚ (C := FGModuleCat ℚ) where
  map {t t' _ _} h h' f _ := (stateEquiv t).trans
    ((perm t.get t'.get (pointPerm h h' f) (pointPerm_spec h h' f)).trans (stateEquiv t').symm)
  map_id {t _} h f _ hid := by
    rw [perm_eq_refl t.get _ _ (fun i => by simp [pointPerm, pointEquiv_eq_self f hid])]
    ext x
    simp
  map_comp {t t' t''} _ _ _ h h' h'' f g fg _ _ _ hc := by
    rw [perm_congr t.get t''.get (pointPerm h h'' fg) ((pointPerm h h' f).trans
      (pointPerm h' h'' g)) _ (fun i => by rw [Equiv.trans_apply, pointPerm_spec,
        pointPerm_spec]) (fun i => by simp [pointPerm, pointEquiv_comp f g fg hc]),
      perm_trans t.get t'.get t''.get _ _ (pointPerm_spec h h' f) (pointPerm_spec h' h'' g)]
    ext x
    simp

end QT.Witnesses.AlgebraicTopology.TQFT.Defect.ReshetikhinTuraev
