import Canon.Other.Proofs.Lemmas.QuantumInvariant.ADOEvaluation

/-!
# Braid words on strands coloured by weight modules

A braid word whose strands carry arbitrary weight modules acts on the tensor product of the
modules. The action is natural: linear maps that are morphisms of modules, one for each label,
pass from the bottom to the top.

## Main definitions

* `Canon.UnrolledWeightModule.lineMap`: the tensor product of linear maps, one for each label.
* `Canon.UnrolledWeightModule.wordMap`: the action of a word.

## Main results

* `Canon.UnrolledWeightModule.wordMap_natural`
* `Canon.UnrolledWeightModule.evalPath_wordSlices_eq_wordMap`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon

namespace SlicedTangle

open ADO

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} (F : κ → C) [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- A negative crossing followed by the positive one that undoes it. -/
theorem sliceMap_cancel' (l : List (TangleEnd κ)) (a b : TangleEnd κ) (k : List (TangleEnd κ))
    {s m : List (TangleEnd κ)} (hs : (⟨l, .crossing b a false, k⟩ : Slice κ Coupon).src = s)
    (hm : (⟨l, .crossing b a false, k⟩ : Slice κ Coupon).tgt = m)
    (hs' : (⟨l, .crossing a b true, k⟩ : Slice κ Coupon).src = m)
    (hm' : (⟨l, .crossing a b true, k⟩ : Slice κ Coupon).tgt = s) :
    sliceMap F G _ hs hm ≫ sliceMap F G _ hs' hm' = 𝟙 _ := by
  subst hs; subst hm
  have e : Generator.eval F G (.crossing b a false) ≫ Generator.eval F G (.crossing a b true) =
      𝟙 (endsObject F [b, a]) := by
    show (endObject F b ◁ (ρ_ (endObject F a)).hom ≫ (β_ (endObject F a) (endObject F b)).inv ≫
        endObject F a ◁ (ρ_ (endObject F b)).inv) ≫
      (endObject F a ◁ (ρ_ (endObject F b)).hom ≫ (β_ (endObject F a) (endObject F b)).hom ≫
        endObject F b ◁ (ρ_ (endObject F a)).inv) = 𝟙 (endObject F b ⊗ endObject F a ⊗ 𝟙_ C)
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv]
  show (𝟙 _ ≫ padEnds F l k _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ padEnds F l k _ ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]
  refine (padEnds_comp F l k _ _).symm.trans ?_
  refine (congrArg (padEnds F l k) e).trans ?_
  exact padEnds_eqToHom F l k rfl

end SlicedTangle

namespace UnrolledWeightModule

open ADO UnrolledQuantumGroup BraidWord

variable {r : ℕ} [r.AtLeastTwo] {κ : Type} {V V' V'' : κ → UnrolledWeightModule r}

/-- The tensor product, along a line of labelled upward ends, of linear maps given for the
labels. -/
def lineMap (φ : ∀ k, (V k).obj →ₗ[ℂ] (V' k).obj) :
    ∀ {m : ℕ} (c : Fin m → κ), EndsVec (upEnds (V ∘ c)) →ₗ[ℂ] EndsVec (upEnds (V' ∘ c))
  | 0, _ => LinearMap.id
  | _ + 1, c => TensorProduct.map (φ (c 0)) (lineMap φ (Fin.tail c))

@[simp] theorem lineMap_consVec (φ : ∀ k, (V k).obj →ₗ[ℂ] (V' k).obj) {m : ℕ}
    (c : Fin (m + 1) → κ) (v : (V (c 0)).obj) (x : EndsVec (upEnds (V ∘ Fin.tail c))) :
    lineMap φ c (consVec (a := (V (c 0), true)) v x) =
      consVec (a := (V' (c 0), true)) (φ (c 0) v) (lineMap φ (Fin.tail c) x) :=
  rfl

theorem lineMap_comp (φ : ∀ k, (V k).obj →ₗ[ℂ] (V' k).obj)
    (ψ : ∀ k, (V' k).obj →ₗ[ℂ] (V'' k).obj) : ∀ {m : ℕ} (c : Fin m → κ),
    lineMap ψ c ∘ₗ lineMap φ c = lineMap (fun k => ψ k ∘ₗ φ k) c
  | 0, _ => rfl
  | _ + 1, c => by
    refine LinearMap.ext fun x => ?_
    induction x using endsVec_cons_induction with
    | h0 => exact (map_zero _).trans (map_zero _).symm
    | hcons v x =>
      exact congrArg (consVec (a := (V'' (c 0), true)) (ψ (c 0) (φ (c 0) v)))
        (LinearMap.congr_fun (lineMap_comp φ ψ (Fin.tail c)) x)
    | hadd x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

theorem lineMap_id : ∀ {m : ℕ} (c : Fin m → κ),
    lineMap (V := V) (fun _ => LinearMap.id) c = LinearMap.id
  | 0, _ => rfl
  | _ + 1, c => by
    refine LinearMap.ext fun x => ?_
    induction x using endsVec_cons_induction with
    | h0 => exact (map_zero _).trans (map_zero _).symm
    | hcons v x =>
      exact congrArg (consVec (a := (V (c 0), true)) v)
        (LinearMap.congr_fun (lineMap_id (Fin.tail c)) x)
    | hadd x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

variable (V)

/-- The coupons of the graphs evaluated here act by themselves. -/
abbrev couponMap ⦃s t : List (TangleEnd (UnrolledWeightModule r))⦄
    (f : CouponColour (UnrolledWeightModule r) s t) : endsObject id s ⟶ endsObject id t := f

/-- The action of one letter on a line of labelled upward ends. -/
def letterMap {n : ℕ} (c : Fin (n + 1) → κ) (l : Fin n × Bool) :
    EndsVec (upEnds (V ∘ c)) →ₗ[ℂ] EndsVec (upEnds (V ∘ coloursAbove c l.1)) :=
  linearMap (sliceMap id couponMap
    (letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) l)
    (src_letterSlice _ l) (tgt_letterSlice _ l))

/-- The action of a word, the first letter lowest. -/
def wordMap {n : ℕ} : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    EndsVec (upEnds (V ∘ c)) →ₗ[ℂ] EndsVec (upEnds (V ∘ topColours c w))
  | [], _ => LinearMap.id
  | l :: w, c => wordMap w (coloursAbove c l.1) ∘ₗ letterMap V c l

variable {V}

section Linear

variable {A B B' D E : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup B'] [Module ℂ B'] [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
  (f : B →ₗ[ℂ] D) (g : A →ₗ[ℂ] B) (h : B' →ₗ[ℂ] D) (k : A →ₗ[ℂ] B')

theorem map_zero_both : f (g 0) = h (k 0) := by simp

theorem map_add_both {x y : A} (hx : f (g x) = h (k x)) (hy : f (g y) = h (k y)) :
    f (g (x + y)) = h (k (x + y)) := by simp [hx, hy]

theorem map_cons_zero_both (c : E →ₗ[ℂ] A) : f (g (c 0)) = h (k (c 0)) := by simp

theorem map_cons_add_both (c : E →ₗ[ℂ] A) {x y : E} (hx : f (g (c x)) = h (k (c x)))
    (hy : f (g (c y)) = h (k (c y))) : f (g (c (x + y))) = h (k (c (x + y))) := by simp [hx, hy]

end Linear

/-- A positive crossing of the first two strands carries linear maps of the two strands as the
braiding does. -/
theorem sliceMap_zero_map {a b a' b' : UnrolledWeightModule r} (f f' : a.obj →ₗ[ℂ] a'.obj)
    (g g' : b.obj →ₗ[ℂ] b'.obj) (c : ℂ)
    (hfg : ∀ v w, rMatrixBraiding a'.obj b'.obj (f v ⊗ₜ[ℂ] g w) =
      c • TensorProduct.map g' f' (rMatrixBraiding a.obj b.obj (v ⊗ₜ[ℂ] w)))
    (k k' : List (TangleEnd (UnrolledWeightModule r))) (F : EndsVec k →ₗ[ℂ] EndsVec k')
    (T : EndsVec ((b, true) :: (a, true) :: k) →ₗ[ℂ] EndsVec ((b', true) :: (a', true) :: k'))
    (hT : ∀ (x : b.obj) (y : a.obj) (z : EndsVec k),
      T (consVec (a := (b, true)) x (consVec (a := (a, true)) y z)) =
        consVec (a := (b', true)) (g' x) (consVec (a := (a', true)) (f' y) (F z)))
    (v : a.obj) (w : b.obj) (u : EndsVec k) :
    linearMap (sliceMap id couponMap (⟨[], .crossing (a', true) (b', true) true, k'⟩ :
        SlicedTangle.Slice _ (CouponColour (UnrolledWeightModule r)))
          (s := (a', true) :: (b', true) :: k') (t := (b', true) :: (a', true) :: k') rfl rfl)
        (consVec (a := (a', true)) (f v) (consVec (a := (b', true)) (g w) (F u))) =
      c • T (linearMap (sliceMap id couponMap (⟨[], .crossing (a, true) (b, true) true, k⟩ :
        SlicedTangle.Slice _ (CouponColour (UnrolledWeightModule r)))
          (s := (a, true) :: (b, true) :: k) (t := (b, true) :: (a, true) :: k) rfl rfl)
        (consVec (a := (a, true)) v (consVec (a := (b, true)) w u))) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (rMatrixBraiding a.obj b.obj (v ⊗ₜ[ℂ] w))
  have hβ : rMatrixBraiding a.obj b.obj (v ⊗ₜ[ℂ] w) =
      ∑ i : S, (1 : ℂ) • (i.1.1 ⊗ₜ[ℂ] i.1.2) := by
    simp only [one_smul]
    exact hS.trans (Finset.sum_coe_sort S fun i => i.1 ⊗ₜ[ℂ] i.2).symm
  have hβ' : rMatrixBraiding a'.obj b'.obj (f v ⊗ₜ[ℂ] g w) =
      ∑ i : S, c • (g' i.1.1 ⊗ₜ[ℂ] f' i.1.2) := by
    rw [hfg, hβ, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [one_smul, TensorProduct.map_tmul]
  refine (sliceMap_zero couponMap a' b' k' rfl rfl _ _ _ _ _ hβ' (F u)).trans ?_
  refine Eq.trans ?_
    (congrArg (c • T ·) (sliceMap_zero couponMap a b k rfl rfl v w _ _ _ hβ u)).symm
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, one_smul, hT]

/-- A positive crossing of the first two strands is natural in their labels. -/
theorem sliceMap_positive_natural (φ : ∀ k, V k ⟶ V' k) :
    ∀ {n : ℕ} (c : Fin (n + 1) → κ) (p : Fin n) (d : Fin (n + 1) → κ)
      (_ : coloursAbove c p = d)
      (hs : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) (p, true)).src =
        upEnds (V ∘ c))
      (ht : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) (p, true)).tgt =
        upEnds (V ∘ d))
      (hs' : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (V' ∘ c) (p, true)).src =
        upEnds (V' ∘ c))
      (ht' : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (V' ∘ c) (p, true)).tgt =
        upEnds (V' ∘ d))
      (x : EndsVec (upEnds (V ∘ c))),
      linearMap (sliceMap id couponMap _ hs' ht') (lineMap (fun k => linearMap (φ k)) c x) =
        lineMap (fun k => linearMap (φ k)) d (linearMap (sliceMap id couponMap _ hs ht) x)
  | 0, _, p, _, _, _, _, _, _, _ => p.elim0
  | n + 1, c, p, d, hd, hs, ht, hs', ht', x => by
    induction p using Fin.cases with
    | zero =>
      obtain rfl : d = Fin.cons (c 1) (Fin.cons (c 0) (Fin.tail (Fin.tail c))) := by
        subst hd
        exact BraidWord.coloursAbove_zero c
      induction x using endsVec_cons_induction with
      | h0 => exact map_zero_both _ _ _ _
      | hadd x y hx hy => exact map_add_both _ _ _ _ hx hy
      | hcons v x =>
        induction x using endsVec_cons_induction with
        | h0 => exact map_cons_zero_both _ _ _ _ _
        | hadd x y hx hy => exact map_cons_add_both _ _ _ _ _ hx hy
        | hcons w u =>
          have e : ∀ W : κ → UnrolledWeightModule r,
              letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c) (0, true) =
              ⟨[], .crossing (W (c 0), true) (W (c 1), true) true,
                upEnds (W ∘ Fin.tail (Fin.tail c))⟩ := fun W => rfl
          rw [sliceMap_of_eq id couponMap (e V') hs' ht', sliceMap_of_eq id couponMap (e V) hs ht]
          exact (sliceMap_zero_map (linearMap (φ (c 0))) (linearMap (φ (c 0)))
            (linearMap (φ (c 1))) (linearMap (φ (c 1))) 1
            (fun v w => (rMatrixBraiding_natural (φ (c 0)).hom (φ (c 1)).hom (V (c 0)).property
              (V (c 1)).property (v ⊗ₜ[ℂ] w)).trans (one_smul ℂ _).symm) _ _
            (lineMap (fun k => linearMap (φ k)) (Fin.tail (Fin.tail c)))
            (lineMap (fun k => linearMap (φ k))
              (Fin.cons (c 1) (Fin.cons (c 0) (Fin.tail (Fin.tail c)))))
            (fun _ _ _ => rfl) v w u).trans (one_smul ℂ _)
    | succ i =>
      obtain rfl : d = Fin.cons (c 0) (BraidWord.coloursAbove (Fin.tail c) i) := by
        subst hd
        exact BraidWord.coloursAbove_succ c i
      induction x using endsVec_cons_induction with
      | h0 => exact map_zero_both _ _ _ _
      | hadd x y hx hy => exact map_add_both _ _ _ _ hx hy
      | hcons v x =>
        have e : ∀ W : κ → UnrolledWeightModule r,
            letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c) (i.succ, true) =
            ⟨(W (c 0), true) :: (upEnds (W ∘ Fin.tail c)).take i,
              (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
                (W ∘ Fin.tail c) (i, true)).gen,
              (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
                (W ∘ Fin.tail c) (i, true)).right⟩ := fun W => rfl
        have step : ∀ (W : κ → UnrolledWeightModule r)
            (hs₀ : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c)
              (i.succ, true)).src = upEnds (W ∘ c))
            (ht₀ : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c)
              (i.succ, true)).tgt =
                upEnds (W ∘ Fin.cons (c 0) (coloursAbove (Fin.tail c) i)))
            (v₀ : (W (c 0)).obj) (x₀ : EndsVec (upEnds (W ∘ Fin.tail c))),
            ∃ hs₁ ht₁, linearMap (sliceMap id couponMap _ hs₀ ht₀)
              (consVec (a := (W (c 0), true)) v₀ x₀) = consVec (a := (W (c 0), true)) v₀
                (linearMap (sliceMap id couponMap (letterSlice
                  (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ Fin.tail c) (i, true))
                    (s := upEnds (W ∘ Fin.tail c))
                    (t := upEnds (W ∘ coloursAbove (Fin.tail c) i)) hs₁ ht₁) x₀) :=
          fun W hs₀ ht₀ v₀ x₀ => ⟨src_letterSlice _ _, tgt_letterSlice _ _,
            congrArg (fun k => linearMap k (consVec (a := (W (c 0), true)) v₀ x₀))
              ((sliceMap_of_eq id couponMap (e W) hs₀ ht₀).trans (sliceMap_cons id couponMap
                (W (c 0), true) ((upEnds (W ∘ Fin.tail c)).take i) _ _ _ _))⟩
        obtain ⟨hs₁, ht₁, e₁⟩ := step V hs ht v x
        obtain ⟨hs₂, ht₂, e₂⟩ := step V' hs' ht' (linearMap (φ (c 0)) v)
          (lineMap (fun k => linearMap (φ k)) (Fin.tail c) x)
        refine e₂.trans (Eq.trans ?_ (congrArg _ e₁).symm)
        exact congrArg (consVec (a := (V' (c 0), true)) (linearMap (φ (c 0)) v))
          (sliceMap_positive_natural φ (Fin.tail c) i _ rfl _ _ _ _ x)

/-- A slice that is a negative crossing and the positive one undoing it, in either order. -/
theorem linearMap_sliceMap_cancel (l : List (TangleEnd (UnrolledWeightModule r)))
    (a b : TangleEnd (UnrolledWeightModule r)) (k : List (TangleEnd (UnrolledWeightModule r)))
    {x y : SlicedTangle.Slice _ (CouponColour (UnrolledWeightModule r))}
    (ex : x = ⟨l, .crossing b a false, k⟩) (ey : y = ⟨l, .crossing a b true, k⟩)
    {s m : List (TangleEnd (UnrolledWeightModule r))} (hs : x.src = s) (hm : x.tgt = m)
    (hs' : y.src = m) (hm' : y.tgt = s) :
    (∀ z, linearMap (sliceMap id couponMap y hs' hm')
        (linearMap (sliceMap id couponMap x hs hm) z) = z) ∧
      ∀ z, linearMap (sliceMap id couponMap x hs hm)
        (linearMap (sliceMap id couponMap y hs' hm') z) = z := by
  subst ex; subst ey
  exact ⟨fun z => congrArg (fun f => linearMap f z)
      (SlicedTangle.sliceMap_cancel' id couponMap l a b k hs hm hs' hm'),
    fun z => congrArg (fun f => linearMap f z) (sliceMap_cancel id couponMap l a b k hs' hm' hs hm)⟩

/-- A negative letter and the positive one above it undo one another. -/
theorem letterMap_false_cancel {n : ℕ} (c : Fin (n + 1) → κ) (p : Fin n)
    (ht : (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
      (V ∘ coloursAbove c p) (p, true)).tgt = upEnds (V ∘ c)) :
    (∀ z, linearMap (sliceMap id couponMap _ (src_letterSlice (V ∘ coloursAbove c p) (p, true)) ht)
        (letterMap V c (p, false) z) = z) ∧
      ∀ y, letterMap V c (p, false) (linearMap
        (sliceMap id couponMap _ (src_letterSlice (V ∘ coloursAbove c p) (p, true)) ht) y) = y :=
  linearMap_sliceMap_cancel ((upEnds (V ∘ coloursAbove c p)).take p)
    ((V ∘ coloursAbove c p) p.castSucc, true) ((V ∘ coloursAbove c p) p.succ, true)
    ((upEnds (V ∘ coloursAbove c p)).drop (p + 2))
    (letterSlice_false (V ∘ c) (V ∘ coloursAbove c p) p rfl) rfl
    (src_letterSlice (V ∘ c) (p, false)) (tgt_letterSlice (V ∘ c) (p, false)) _ ht

/-- A letter is natural in the labels. -/
theorem letterMap_natural (φ : ∀ k, V k ⟶ V' k) {n : ℕ} (c : Fin (n + 1) → κ) (l : Fin n × Bool) :
    letterMap V' c l ∘ₗ lineMap (fun k => linearMap (φ k)) c =
      lineMap (fun k => linearMap (φ k)) (coloursAbove c l.1) ∘ₗ letterMap V c l := by
  obtain ⟨p, _ | _⟩ := l
  swap
  · refine LinearMap.ext fun x => ?_
    exact sliceMap_positive_natural φ c p (coloursAbove c p) rfl (src_letterSlice (V ∘ c) (p, true))
      (tgt_letterSlice (V ∘ c) (p, true)) (src_letterSlice (V' ∘ c) (p, true))
      (tgt_letterSlice (V' ∘ c) (p, true)) x
  refine LinearMap.ext fun x => ?_
  have hc : coloursAbove (coloursAbove c p) p = c := coloursAbove_coloursAbove c p
  have ht : ∀ W : κ → UnrolledWeightModule r,
      (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
        (W ∘ coloursAbove c p) (p, true)).tgt = upEnds (W ∘ c) := fun W => by
    rw [tgt_letterSlice]
    exact congrArg upEnds (congrArg (W ∘ ·) hc)
  have key := sliceMap_positive_natural φ (coloursAbove c p) p c hc
    (src_letterSlice _ _) (ht V) (src_letterSlice _ _) (ht V') (letterMap V c (p, false) x)
  rw [(letterMap_false_cancel c p (ht V)).1 x] at key
  exact (congrArg (letterMap V' c (p, false)) key.symm).trans
    ((letterMap_false_cancel c p (ht V')).2 _)

/-- **A word is natural in the labels.** -/
theorem wordMap_natural (φ : ∀ k, V k ⟶ V' k) {n : ℕ} :
    ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
      wordMap V' w c ∘ₗ lineMap (fun k => linearMap (φ k)) c =
        lineMap (fun k => linearMap (φ k)) (topColours c w) ∘ₗ wordMap V w c
  | [], _ => rfl
  | l :: w, c => by
    show (wordMap V' w _ ∘ₗ letterMap V' c l) ∘ₗ _ = _ ∘ₗ wordMap V w _ ∘ₗ letterMap V c l
    rw [LinearMap.comp_assoc, letterMap_natural φ c l, ← LinearMap.comp_assoc,
      wordMap_natural φ w, LinearMap.comp_assoc]
    rfl

/-- The evaluation of the slices of a word is the action of the word. -/
theorem evalPath_wordSlices_eq_wordMap {n : ℕ} : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ)
    (hp : SlicedTangle.IsPath (upEnds (V ∘ c))
      (wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) w)
      (upEnds (V ∘ topColours c w))),
    linearMap (SlicedTangle.evalPath id couponMap _ hp) = wordMap V w c
  | [], _, _ => rfl
  | l :: w, c, hp => by
    have ht := tgt_letterSlice (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) l
    have hw : SlicedTangle.IsPath (upEnds (V ∘ coloursAbove c l.1))
        (wordSlices (Coupon := CouponColour (UnrolledWeightModule r))
          (V ∘ coloursAbove c l.1) w)
        (upEnds (V ∘ topColours (coloursAbove c l.1) w)) := ht ▸ hp.2
    refine (congrArg linearMap (evalPath_cons id couponMap _ hp ht hw)).trans ?_
    show linearMap (SlicedTangle.evalPath id couponMap _ hw) ∘ₗ _ = _
    rw [evalPath_wordSlices_eq_wordMap w _ hw]
    rfl

end UnrolledWeightModule

end Canon
