/-
Tests for source, target and identities in an n-fold Segal space.
-/
import Canon.Lemmas.FurtherTheory.AbsorbingCells
import Canon.Lemmas.Links3.HigherCat.ProductNerve
import Canon.Published3.HigherCat.GlobularSpace

/-!
# Tests for the globular space of an n-fold Segal space

* An identity goes from its morphism to itself.
* Example: cubes of arrows in `n` categories.  Source and target of a cube are the sides at the two
  ends of its last arrow, and the identity has an identity arrow there.
* In an n-fold Segal space the source and the target of a morphism have the same source and the same
  target, up to a path.
* Maps of n-uple simplicial spaces preserve sources, targets and identities.
-/

namespace Published3.GlobularSpaceSanity

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.CubeBoundary GlobularSpace
open FurtherTheory.AbsorbingCells (freezeFunctor_map_val)

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (k : ℕ)

theorem identity_comp_source : identity X k ≫ source X k = 𝟙 _ := by
  rw [identity, source, ← X.map_comp, ← op_comp, sideIndex_projIndex, op_id, X.map_id]

theorem identity_comp_target : identity X k ≫ target X k = 𝟙 _ := by
  rw [identity, target, ← X.map_comp, ← op_comp, sideIndex_projIndex, op_id, X.map_id]

/-- Beyond the dimension `n` there are only identities. -/
theorem source_comp_identity_of_le (hk : n ≤ k) : source X k ≫ identity X k = 𝟙 _ := by
  have h : projIndex k ≫ sideIndex k 0 = 𝟙 (cellIndex n (k + 1)) := by
    funext j
    ext t
    change (if (j : ℕ) = k then 0 else if (j : ℕ) = k then 0 else (t : ℕ)) = t
    rw [if_neg (by omega), if_neg (by omega)]
  rw [identity, source, ← X.map_comp, ← op_comp, h, op_id, X.map_id]

section Cubes

variable (C : Fin n → Type u) [∀ i, Category.{v} (C i)]
  (w : ∀ i, ComposableArrows (C i) (cellIndex n (k + 1) i).len) (i : Fin n)

/-- In the direction `k` the source of a cube consists of the object at which the arrow of the cube
begins; in the other directions it has the same ends as the cube. -/
theorem source_productNerve :
    let s : ∀ i, ComposableArrows (C i) (cellIndex n k i).len :=
      (source (productNerve C) k).app (op ⦋0⦌) w
    (s i).left = (w i).left ∧ (s i).right = if (i : ℕ) = k then (w i).left else (w i).right := by
  refine ⟨congrArg (w i).obj (Fin.ext ?_), ?_⟩
  · change (if (i : ℕ) = k then 0 else 0) = 0
    exact ite_self 0
  · split_ifs with h
    · refine congrArg (w i).obj (Fin.ext ?_)
      change (if (i : ℕ) = k then 0 else (cellIndex n k i).len) = 0
      exact if_pos h
    · refine congrArg (w i).obj (Fin.ext ?_)
      change (if (i : ℕ) = k then 0 else (cellIndex n k i).len) = (cellIndex n (k + 1) i).len
      rw [if_neg h, cellIndex_len, cellIndex_len]
      congr 1
      simp
      omega

/-- In the direction `k` the target of a cube consists of the object at which the arrow of the cube
ends; in the other directions it has the same ends as the cube. -/
theorem target_productNerve :
    let s : ∀ i, ComposableArrows (C i) (cellIndex n k i).len :=
      (target (productNerve C) k).app (op ⦋0⦌) w
    (s i).left = (if (i : ℕ) = k then (w i).right else (w i).left) ∧ (s i).right = (w i).right := by
  have h1 : (cellIndex n (k + 1) i).len = if (i : ℕ) = k then 1 else (cellIndex n k i).len := by
    rw [cellIndex_len, cellIndex_len]
    split_ifs <;> omega
  refine ⟨?_, congrArg (w i).obj (Fin.ext (Eq.trans ?_ h1.symm))⟩
  · split_ifs with h
    · refine congrArg (w i).obj (Fin.ext ?_)
      change (if (i : ℕ) = k then 1 else 0) = (cellIndex n (k + 1) i).len
      rw [h1, if_pos h, if_pos h]
    · refine congrArg (w i).obj (Fin.ext ?_)
      exact if_neg h
  · rfl

end Cubes

section Arrows

variable {C : Type u} [Category.{v} C] {a b : C}

/-- The source of an arrow `f : a ⟶ b` of a category is the object `a`. -/
theorem source_arrow (f : a ⟶ b) :
    (source (productNerve fun _ : Fin 1 => C) 0).app (op ⦋0⦌)
      (Fin.cons (ComposableArrows.mk₁ f) finZeroElim) = fun _ => ComposableArrows.mk₀ a := by
  funext i
  obtain rfl := Subsingleton.elim i 0
  exact ComposableArrows.ext₀ rfl

/-- The target of an arrow `f : a ⟶ b` of a category is the object `b`. -/
theorem target_arrow (f : a ⟶ b) :
    (target (productNerve fun _ : Fin 1 => C) 0).app (op ⦋0⦌)
      (Fin.cons (ComposableArrows.mk₁ f) finZeroElim) = fun _ => ComposableArrows.mk₀ b := by
  funext i
  obtain rfl := Subsingleton.elim i 0
  exact ComposableArrows.ext₀ rfl

/-- The identity of an object `a` of a category is the identity arrow. -/
theorem identity_arrow :
    (identity (productNerve fun _ : Fin 1 => C) 0).app (op ⦋0⦌) (fun _ => ComposableArrows.mk₀ a) =
      Fin.cons (ComposableArrows.mk₁ (𝟙 a)) finZeroElim := by
  funext i
  obtain rfl := Subsingleton.elim i 0
  refine ComposableArrows.ext₁ rfl rfl ?_
  change 𝟙 a = 𝟙 a ≫ 𝟙 a ≫ 𝟙 a
  simp

end Arrows

/-! ### Globularity -/

section Globular

/-- Two maps that are left inverse to the same weak equivalence agree on path components. -/
theorem mapπ₀_eq_of_retraction {K L : SSet.{u}} {p : K ⟶ L} (hp : IsWeakEquivalence p)
    {s t : L ⟶ K} (hs : p ≫ s = 𝟙 K) (ht : p ≫ t = 𝟙 K) : SSet.mapπ₀ s = SSet.mapπ₀ t := by
  funext c
  obtain ⟨d, rfl⟩ := hp.bijective_mapπ₀.2 c
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hs, ht]

theorem freezeFunctor_len (i j : Fin n) (K x : Fin n → SimplexCategory) :
    ((freezeFunctor i K).obj x j).len =
      if j < i then (K j).len else if j = i then 0 else (x j).len := by
  change ((ite _ _ (ite _ _ _) : (Fin n → SimplexCategory) ⥤ SimplexCategory).obj x).len = _
  split_ifs <;> rfl

/-- The `k`-morphisms among the `(k + 2)`-morphisms: two successive faces. -/
theorem mapπ₀_sideIndex_comp_sideIndex (hX : IsNFoldSegal X) (hk : k < n) (δ : Fin 2) :
    SSet.mapπ₀ (X.map (sideIndex k δ ≫ sideIndex (k + 1) 0).op) =
      SSet.mapπ₀ (X.map (sideIndex k δ ≫ sideIndex (k + 1) 1).op) := by
  let i : Fin n := ⟨k, hk⟩
  let F := freezeFunctor i (cellIndex n k)
  have hz (j : Fin n) : (F.obj (zeroIndex n) j).len = if (j : ℕ) < k then 1 else 0 := by
    rw [freezeFunctor_len, cellIndex_len]
    simp only [i, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> rfl
  have hc (j : Fin n) : (F.obj (cellIndex n (k + 2)) j).len =
      if (j : ℕ) < k ∨ (j : ℕ) = k + 1 then 1 else 0 := by
    rw [freezeFunctor_len, cellIndex_len, cellIndex_len]
    simp only [i, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> omega
  let σ (ε : Fin 2) : F.obj (zeroIndex n) ⟶ F.obj (cellIndex n (k + 2)) := fun j =>
    homOfVal (fun t => if (j : ℕ) = k + 1 then (ε : ℕ) else (t : ℕ))
      (fun s t hst => by
        have : (s : ℕ) ≤ t := hst
        split_ifs <;> omega)
      fun t => by
        have := t.isLt
        have := hz j
        have := hc j
        split_ifs at * <;> omega
  let ι : cellIndex n k ⟶ F.obj (zeroIndex n) := fun j => homOfVal (fun t => (t : ℕ))
    (fun _ _ h => h) fun t => by
      have := t.isLt
      have := hz j
      have := cellIndex_len n k j
      omega
  let β : F.obj (cellIndex n (k + 2)) ⟶ cellIndex n (k + 2) := fun j =>
    homOfVal (fun t => if (j : ℕ) = k then (δ : ℕ) else (t : ℕ))
      (fun s t hst => by
        have : (s : ℕ) ≤ t := hst
        split_ifs <;> omega)
      fun t => by
        have := t.isLt
        have := hc j
        have := cellIndex_len n (k + 2) j
        split_ifs at * <;> omega
  have h1 (ε : Fin 2) : sideIndex k δ ≫ sideIndex (k + 1) ε = ι ≫ σ ε ≫ β := by
    funext j
    ext t
    change (if (j : ℕ) = k + 1 then (ε : ℕ) else if (j : ℕ) = k then (δ : ℕ) else (t : ℕ)) =
      if (j : ℕ) = k then (δ : ℕ) else if (j : ℕ) = k + 1 then (ε : ℕ) else (t : ℕ)
    split_ifs <;> omega
  have h2 (ε : Fin 2) : σ ε ≫ F.map (toZero (cellIndex n (k + 2))) = 𝟙 _ := by
    funext j
    ext t
    have ht := t.isLt
    have hl := hz j
    rcases le_or_gt j i with h | h
    · refine (freezeFunctor_map_val i _ _ h _).trans (if_neg ?_)
      have : (j : ℕ) ≤ k := h
      omega
    · have : k < (j : ℕ) := h
      have hs := (((σ ε ≫ F.map (toZero (cellIndex n (k + 2)))) j).toOrderHom t).isLt
      have h0 : ((𝟙 (F.obj (zeroIndex n)) : F.obj (zeroIndex n) ⟶ _) j).toOrderHom t = t := rfl
      rw [if_neg (by omega)] at hl
      rw [h0]
      omega
  have h3 (ε : Fin 2) : X.map (F.map (toZero (cellIndex n (k + 2)))).op ≫ X.map (σ ε).op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, h2, op_id, X.map_id]
  have h4 := mapπ₀_eq_of_retraction (hX.2 i (cellIndex n k) (cellIndex n (k + 2))) (h3 0) (h3 1)
  funext c
  simp only [h1, op_comp, X.map_comp, SSet.mapπ₀_comp_apply, h4]

/-- **Globularity**: up to a path, the source and the target of a morphism have the same source and
the same target. -/
theorem mapπ₀_source_eq (hX : IsNFoldSegal X) (hk : k < n) :
    SSet.mapπ₀ (source X (k + 1) ≫ source X k) = SSet.mapπ₀ (target X (k + 1) ≫ source X k) ∧
      SSet.mapπ₀ (source X (k + 1) ≫ target X k) = SSet.mapπ₀ (target X (k + 1) ≫ target X k) := by
  simp only [source, target, ← X.map_comp, ← op_comp]
  exact ⟨mapπ₀_sideIndex_comp_sideIndex X k hX hk 0, mapπ₀_sideIndex_comp_sideIndex X k hX hk 1⟩

end Globular

/-! ### Functors -/

variable {X} {Y : NUpleSimplicialSpace.{u} n} (F : X ⟶ Y)

/-- A map of n-uple simplicial spaces preserves sources, targets and identities. -/
theorem source_comp_app :
    source X k ≫ F.app _ = F.app _ ≫ source Y k ∧ target X k ≫ F.app _ = F.app _ ≫ target Y k ∧
      identity X k ≫ F.app _ = F.app _ ≫ identity Y k :=
  ⟨F.naturality _, F.naturality _, F.naturality _⟩

end Published3.GlobularSpaceSanity
