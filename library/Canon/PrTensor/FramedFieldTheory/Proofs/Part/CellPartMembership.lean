/-
Membership of cells in parts cut out by cells of globular shapes.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Component

/-!
# Membership in parts cut out by globular cells

The part of an n-fold Segal space on a class of cells asks for every restriction of a point to
the shapes of the class. When these shapes are globular and degenerate cells on members are in
the class, only faces have to be tested: globularity moves a degenerate side to the last
direction of a cell. So a cell is in the part when it is in its class and its two faces are in
the part.

## Main results

* `BraidedDualizability.FramedPart.globularShape`, `globularProj`, `globularFace`.
* `BraidedDualizability.FramedPart.cellPart_eq_faceSet`: only injective restrictions matter.
* `BraidedDualizability.FramedPart.mem_cellPart_zeroIndex_iff`,
  `mem_cellPart_globularShape_succ_iff`: cells in the part.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace BraidedDualizability.FramedPart

variable {n : ℕ}

/-- The shape of a cell of dimension `j`: lengths one in the first `j` directions and zero in
the others. -/
def globularShape (n j : ℕ) : Fin n → SimplexCategory :=
  fun l => if (l : ℕ) < j then ⦋1⦌ else ⦋0⦌

theorem globularShape_zero : globularShape n 0 = zeroIndex n :=
  funext fun _ => if_neg (Nat.not_lt_zero _)

theorem globularShape_of_lt {j : ℕ} {l : Fin n} (h : (l : ℕ) < j) :
    globularShape n j l = ⦋1⦌ :=
  if_pos h

theorem globularShape_of_le {j : ℕ} {l : Fin n} (h : j ≤ (l : ℕ)) :
    globularShape n j l = ⦋0⦌ :=
  if_neg (Nat.not_lt.2 h)

theorem globularShape_succ_eq {p l : Fin n} (h : l ≠ p) :
    globularShape n (p + 1) l = globularShape n p l := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [globularShape_of_lt (show (l : ℕ) < p + 1 by omega), globularShape_of_lt h]
  · rw [globularShape_of_le (show (p : ℕ) + 1 ≤ l from h),
      globularShape_of_le (show (p : ℕ) ≤ l by omega)]

theorem len_globularShape_le (n j : ℕ) (l : Fin n) : (globularShape n j l).len ≤ 1 := by
  rcases lt_or_ge (l : ℕ) j with h | h
  · rw [globularShape_of_lt h, SimplexCategory.len_mk]
  · rw [globularShape_of_le h, SimplexCategory.len_mk]
    exact Nat.zero_le 1

/-- The degeneracy of cells of dimension `p` to cells of dimension `p + 1`. -/
def globularProj (p : Fin n) : globularShape n (p + 1) ⟶ globularShape n p :=
  fun l => if h : l = p then SimplexCategory.const _ _ 0
    else eqToHom (globularShape_succ_eq h)

/-- The two faces of dimension `p` of a cell of dimension `p + 1`. -/
def globularFace (p : Fin n) (e : Fin 2) : globularShape n p ⟶ globularShape n (p + 1) :=
  fun l => if h : l = p then
      SimplexCategory.const _ _ e ≫
        eqToHom (show ⦋1⦌ = _ from (globularShape_of_lt (h ▸ Nat.lt_succ_self _)).symm)
    else eqToHom (globularShape_succ_eq h).symm

theorem globularProj_comp_globularFace_of_ne {p l : Fin n} (e : Fin 2) (h : l ≠ p) :
    globularProj p l ≫ globularFace p e l = 𝟙 _ := by
  rw [globularProj, globularFace, dif_neg h, dif_neg h, eqToHom_trans, eqToHom_refl]

/-- A map out of a point is injective. -/
theorem injective_of_len_zero {a b : SimplexCategory} (ha : a.len = 0) (f : a ⟶ b) :
    Function.Injective f.toOrderHom := fun x y _ => Fin.ext (by omega)

/-- A map from a simplex of dimension at most one that is not injective factors through a
point. -/
theorem exists_factor_of_not_injective {a b : SimplexCategory} (ha : a.len ≤ 1) (f : a ⟶ b)
    (hf : ¬ Function.Injective f.toOrderHom) :
    ∃ g : (⦋0⦌ : SimplexCategory) ⟶ b, SimplexCategory.const a ⦋0⦌ 0 ≫ g = f := by
  refine ⟨SimplexCategory.const ⦋0⦌ b (f.toOrderHom 0), ?_⟩
  ext x : 3
  change f.toOrderHom 0 = f.toOrderHom x
  by_contra h
  refine hf fun y z hyz => ?_
  by_contra hne
  have hy := y.isLt
  have hz := z.isLt
  have hx := x.isLt
  have : x ≠ 0 := fun e => h (by rw [e])
  have hx0 : (x : ℕ) ≠ 0 := fun e => this (Fin.ext e)
  rcases Nat.eq_zero_or_pos (y : ℕ) with hy0 | hy0
  · obtain rfl : y = 0 := Fin.ext hy0
    obtain rfl : z = x := Fin.ext (by
      have : (z : ℕ) ≠ 0 := fun e => hne (Fin.ext e).symm
      omega)
    exact h hyz
  · obtain rfl : y = x := Fin.ext (by omega)
    obtain rfl : z = 0 := Fin.ext (by
      have : (z : ℕ) ≠ (y : ℕ) := fun e => hne (Fin.ext e).symm
      omega)
    exact h hyz.symm

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The points all whose injective restrictions to levels of given shapes lie in given sets. -/
def faceSet (S : Set (Fin n → SimplexCategory))
    (Q : ∀ (m : SegalGamma) (σ : Fin n → SimplexCategory),
      Set (((C.obj m).obj (op σ)) _⦋0⦌)) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : Set (((C.obj m).obj K) _⦋0⦌) :=
  {z | ∀ σ ∈ S, ∀ v : σ ⟶ K.unop, (∀ l, Function.Injective (v l).toOrderHom) →
    ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ Q m σ}

variable {S : Set (Fin n → SimplexCategory)} {Q : ∀ (m : SegalGamma) (σ : Fin n → SimplexCategory),
  Set (((C.obj m).obj (op σ)) _⦋0⦌)}

/-- A point of level zero is in the part exactly when its degenerate cells are in their sets. -/
theorem mem_cellPart_zeroIndex_iff {m : SegalGamma}
    {z : ((C.obj m).obj (op (zeroIndex n))) _⦋0⦌} :
    z ∈ cellPart S Q m (op (zeroIndex n)) ↔
      ∀ σ ∈ S, ((C.obj m).map (toZero σ).op).app (op ⦋0⦌) z ∈ Q m σ :=
  ⟨fun h σ hσ => h σ hσ (toZero σ), fun h σ hσ v => hom_zeroIndex_ext v (toZero σ) ▸ h σ hσ⟩

variable (hX : ∀ m, IsNFoldSegal (C.obj m))
  (hS : ∀ σ ∈ S, ∃ j ≤ n, σ = globularShape n j)
  (hQ : ∀ m, ∀ σ ∈ S, ∀ x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ Q m σ → y ∈ Q m σ)
  (hdeg : ∀ (m : SegalGamma) (p : Fin n), globularShape n (p + 1) ∈ S →
    ∀ y ∈ faceSet S Q m (op (globularShape n p)),
      ((C.obj m).map (globularProj p).op).app (op ⦋0⦌) y ∈ Q m (globularShape n (p + 1)))

omit hX hS hQ hdeg in
/-- An injective map between globular shapes does not lower the dimension. -/
theorem le_of_injective_globularShape {j q : ℕ} (hj : j ≤ n)
    (u : globularShape n j ⟶ globularShape n q)
    (hu : ∀ l, Function.Injective (u l).toOrderHom) : j ≤ q := by
  by_contra! h
  let l : Fin n := ⟨q, by omega⟩
  have ha : (globularShape n j l).len = 1 := by
    rw [globularShape_of_lt (show (l : ℕ) < j from h), SimplexCategory.len_mk]
  have hb : (globularShape n q l).len = 0 := by
    rw [globularShape_of_le (show q ≤ (l : ℕ) from le_rfl), SimplexCategory.len_mk]
  have := Fintype.card_le_of_injective _ (hu l)
  simp only [Fintype.card_fin, ha, hb] at this
  omega

include hX hS hQ hdeg in
/-- Restrictions to globular shapes are in their sets once the injective ones are. -/
theorem map_mem_of_mem_faceSet (j : ℕ) : ∀ (m : SegalGamma) (K : Fin n → SimplexCategory),
    ∀ z ∈ faceSet S Q m (op K), j ≤ n → globularShape n j ∈ S →
      ∀ v : globularShape n j ⟶ K,
        ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ Q m (globularShape n j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro m K z hz hjn hσ v
    by_cases hv : ∀ l, Function.Injective (v l).toOrderHom
    · exact hz _ hσ v hv
    rw [not_forall] at hv
    obtain ⟨i, hi⟩ := hv
    have hij : (i : ℕ) < j := by
      by_contra h
      exact hi (injective_of_len_zero
        (by rw [globularShape_of_le (not_lt.1 h), SimplexCategory.len_mk]) _)
    obtain ⟨g, hg⟩ := exists_factor_of_not_injective (len_globularShape_le n j i) (v i) hi
    let F := freezeFunctor i (globularShape n j)
    let T := F.obj (globularShape n j)
    have hT : ∀ l, l ≠ i → T l = globularShape n j l := fun l h => by
      rcases lt_trichotomy l i with h' | h' | h'
      · simp [T, F, freezeFunctor, h']
      · exact absurd h' h
      · simp [T, F, freezeFunctor, not_lt.2 h'.le, h]
    have hTi : T i = ⦋0⦌ := by simp [T, F, freezeFunctor]
    let d : globularShape n j ⟶ T := fun l => if h : l = i then
        SimplexCategory.const _ ⦋0⦌ 0 ≫ eqToHom (h ▸ hTi.symm)
      else eqToHom (hT l h).symm
    let v' : T ⟶ K := fun l => if h : l = i then eqToHom (h ▸ hTi) ≫ (h.symm ▸ g)
      else eqToHom (hT l h) ≫ v l
    have hd : d ≫ v' = v := funext fun l => by
      by_cases h : l = i
      · subst h
        simp [d, v', ← hg]
      · simp [d, v', h]
    let q : T ⟶ F.obj (zeroIndex n) := F.map (toZero _)
    let s : F.obj (zeroIndex n) ⟶ T :=
      F.map (fun l => SimplexCategory.const ⦋0⦌ (globularShape n j l) 0)
    have hsq : s ≫ q = 𝟙 _ := by
      rw [← F.map_comp, ← F.map_id]
      exact congrArg F.map (hom_zeroIndex_ext _ _)
    let X := C.obj m
    let act : ∀ {A B : Fin n → SimplexCategory} (_ : A ⟶ B),
        (X.obj (op B)) _⦋0⦌ → (X.obj (op A)) _⦋0⦌ := fun f x => (X.map f.op).app (op ⦋0⦌) x
    have act_comp : ∀ {A B D : Fin n → SimplexCategory} (f : A ⟶ B) (f' : B ⟶ D) (x),
        act (f ≫ f') x = act f (act f' x) := fun f f' x => by
      simp only [act, op_comp, Functor.map_comp, NatTrans.comp_app_apply]
    have hπ : SSet.π₀.mk (act q (act s (act v' z))) = SSet.π₀.mk (act v' z) := by
      obtain ⟨c, hc⟩ := ((hX m).2 i (globularShape n j) (globularShape n j)).bijective_mapπ₀.2
        (SSet.π₀.mk (act v' z))
      obtain ⟨x, rfl⟩ := c.mk_surjective
      change SSet.π₀.mk (act q x) = _ at hc
      have h₁ : SSet.π₀.mk (act s (act q x)) = SSet.π₀.mk (act s (act v' z)) :=
        congrArg (SSet.mapπ₀ (X.map s.op)) hc
      rw [← act_comp, hsq] at h₁
      have h₂ : act (𝟙 _) x = x := by
        simp only [act, op_id, CategoryTheory.Functor.map_id]
        rfl
      rw [h₂] at h₁
      exact (congrArg (SSet.mapπ₀ (X.map q.op)) h₁).symm.trans hc
    have hπd : SSet.π₀.mk (act (d ≫ q) (act s (act v' z))) = SSet.π₀.mk (act v z) := by
      rw [act_comp, ← hd, act_comp]
      exact congrArg (SSet.mapπ₀ (X.map d.op)) hπ
    refine hQ m _ hσ _ _ hπd ?_
    -- the last direction of the cell is degenerate
    obtain ⟨p', rfl⟩ : ∃ p', j = p' + 1 := ⟨j - 1, by omega⟩
    let p : Fin n := ⟨p', hjn⟩
    have hF : F.obj (zeroIndex n) p = ⦋0⦌ := by
      rcases eq_or_ne p i with h | h
      · subst h
        simp [F, freezeFunctor]
      · have h' : ¬ p < i := not_lt.2 (Fin.le_def.2 (show (i : ℕ) ≤ p' by omega))
        simp [F, freezeFunctor, h', h]
    have hlast : globularProj p ≫ globularFace p 0 ≫ d ≫ q = d ≫ q := funext fun l => by
      by_cases h : l = p
      · subst h
        have : Subsingleton (globularShape n (p' + 1) p ⟶ F.obj (zeroIndex n) p) := by
          rw [hF]
          exact ⟨fun f f' => SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))⟩
        exact Subsingleton.elim _ _
      · rw [Pi.comp_apply, Pi.comp_apply, ← Category.assoc]
        exact (congrArg (· ≫ (d ≫ q) l) (globularProj_comp_globularFace_of_ne 0 h)).trans
          (Category.id_comp _)
    rw [← hlast, act_comp (globularProj p)]
    refine hdeg m p hσ _ fun τ hτ u hu => ?_
    obtain ⟨j', hj', rfl⟩ := hS τ hτ
    have hlt : j' < p' + 1 := Nat.lt_succ_of_le (le_of_injective_globularShape hj' u hu)
    have := ih j' hlt m K z hz hj' hτ (u ≫ globularFace p 0 ≫ d ≫ q ≫ s ≫ v')
    simpa only [act, op_comp, Functor.map_comp, NatTrans.comp_app_apply] using this

include hX hS hQ hdeg in
/-- Only injective restrictions have to be tested. -/
theorem cellPart_eq_faceSet (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    cellPart S Q m K = faceSet S Q m K := by
  refine Set.ext fun z => ⟨fun h σ hσ v _ => h σ hσ v, fun h σ hσ v => ?_⟩
  obtain ⟨j, hj, rfl⟩ := hS σ hσ
  exact map_mem_of_mem_faceSet hX hS hQ hdeg j m K.unop z h hj hσ v

include hX hS hQ hdeg in
/-- A cell of dimension `p + 1` is in the part exactly when it is in its set, if it has a
shape of the class, and its two faces of dimension `p` are in the part. -/
theorem mem_cellPart_globularShape_succ_iff {m : SegalGamma} (p : Fin n)
    {z : ((C.obj m).obj (op (globularShape n (p + 1)))) _⦋0⦌} :
    z ∈ cellPart S Q m (op (globularShape n (p + 1))) ↔
      (globularShape n (p + 1) ∈ S → z ∈ Q m (globularShape n (p + 1))) ∧
        ∀ e, ((C.obj m).map (globularFace p e).op).app (op ⦋0⦌) z ∈
          cellPart S Q m (op (globularShape n p)) := by
  refine ⟨fun h => ⟨fun hσ => mem_of_mem_cellPart hσ h, fun e => map_mem_cellPart _ h⟩,
    fun ⟨h, hface⟩ => ?_⟩
  rw [cellPart_eq_faceSet hX hS hQ hdeg]
  intro σ hσ v hv
  obtain ⟨j, hj, rfl⟩ := hS σ hσ
  change globularShape n j ⟶ globularShape n (p + 1) at v
  have hjp := le_of_injective_globularShape hj v hv
  rcases hjp.eq_or_lt with rfl | hlt
  · have : v = 𝟙 _ := funext fun l => by
      have hb := (hv l).bijective_of_finite
      have := SimplexCategory.isIso_of_bijective hb
      exact SimplexCategory.eq_id_of_isIso (v l)
    rw [this, op_id, CategoryTheory.Functor.map_id]
    exact h hσ
  · have hp : globularShape n j p = ⦋0⦌ := globularShape_of_le (Nat.lt_succ_iff.1 hlt)
    have hlast : globularShape n (p + 1) p = ⦋1⦌ := globularShape_of_lt (Nat.lt_succ_self _)
    let e : Fin 2 := ((v p ≫ eqToHom hlast).toOrderHom 0)
    have hve : v ≫ globularProj p ≫ globularFace p e = v := funext fun l => by
      by_cases hl : l = p
      · subst hl
        have key : ∀ {a b : SimplexCategory} (_ : a = ⦋0⦌) (hb : b = ⦋1⦌) (w : a ⟶ b)
            {c : SimplexCategory} (f : b ⟶ c),
            w ≫ f ≫ SimplexCategory.const c ⦋1⦌ ((w ≫ eqToHom hb).toOrderHom 0) ≫
              eqToHom hb.symm = w := by
          rintro a b rfl rfl w c f
          ext x : 3
          fin_cases x
          rfl
        simp only [Pi.comp_apply, globularProj, globularFace, dif_pos]
        exact key hp hlast (v l) _
      · rw [Pi.comp_apply, Pi.comp_apply, globularProj_comp_globularFace_of_ne e hl,
          Category.comp_id]
    rw [← hve, op_comp, Functor.map_comp, op_comp, Functor.map_comp]
    simp only [NatTrans.comp_app_apply]
    have := hface e _ hσ (v ≫ globularProj p)
    simpa only [op_comp, Functor.map_comp, NatTrans.comp_app_apply] using this

end BraidedDualizability.FramedPart
