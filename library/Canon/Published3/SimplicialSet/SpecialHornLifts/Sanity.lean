/-
Tests for maps that lift special outer horns.
-/
import Canon.Export.Higher.EquivalenceHornFillers.Sanity
import Canon.Lemmas.InfinityCat.ColimitTwoCocycles
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Published3.SimplicialSet.SpecialHornLifts
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Tests for `Published3.HasEquivalenceHornLifts`

* A simplicial set fills special outer horns exactly when its map to a point lifts them. So there is
  a simplicial set whose map to a point lifts the special left horns but not the right ones.
* Kan fibrations over a quasicategory lift special outer horns, and so does the pullback to a
  quasicategory of a map that lifts them.
* The map of nerves of a monotone map of preorders lifts special outer horns exactly if equivalences
  lift to equivalences with a given end. The inclusion of a point into two equivalent points does
  not.
* The inclusion of the point into a Kan complex of the type `K(ℤ/2, 2)` does not lift special left
  horns, although the point fills them.
-/

namespace Published3.HasEquivalenceHornLiftsSanity

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat HigherCat

variable {X Y Z : SSet.{u}}

/-- Whether the class of an edge is an isomorphism does not depend on the names of its ends. -/
lemma isIso_homMk_iff {x y : X _⦋0⦌} (e : Edge x y) :
    IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' e.edge).toTruncated) ↔
      IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact Iff.rfl

/-- The class of a degenerate edge is an isomorphism. -/
lemma isIso_homMk_σ (x : X _⦋0⦌) :
    IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (X.σ 0 x)).toTruncated) :=
  (isIso_homMk_iff (Edge.id x)).2 (isIso_homMk_of_invStruct (Edge.InvStruct.invStructId x))

/-- A simplicial set fills special outer horns exactly when its map to a terminal object lifts them.
-/
theorem hasEquivalenceHornFillers_iff (hZ : Limits.IsTerminal Z) :
    Export.HasEquivalenceHornFillers X ↔ HasEquivalenceHornLifts (hZ.from X) := by
  refine ⟨fun h ↦ ⟨fun j x e _ _ ↦ ⟨X.σ 0 x, ?_, SSet.yonedaEquiv.symm.injective (hZ.hom_ext _ _),
      isIso_homMk_σ x⟩,
    fun n f _ _ hf ↦ (h.2 n f hf).imp fun _ hg ↦ ⟨hg, hZ.hom_ext _ _⟩,
    fun n f _ _ hf ↦ (h.1 n f hf).imp fun _ hg ↦ ⟨hg, hZ.hom_ext _ _⟩⟩, fun h ↦
    ⟨fun n f hf ↦ (h.left n f (hZ.from _) (hZ.hom_ext _ _) hf).imp fun _ hg ↦ hg.1,
      fun n f hf ↦ (h.right n f (hZ.from _) (hZ.hom_ext _ _) hf).imp fun _ hg ↦ hg.1⟩⟩
  fin_cases j
  · exact SSet.δ_comp_σ_self_apply (i := 0) x
  · exact SSet.δ_comp_σ_succ_apply (i := 0) x

/-- A simplicial set whose map to a terminal object lifts the special left horns, but not the right
ones. -/
theorem not_from_asymmetricComplex {Z : SSet.{0}} (hZ : Limits.IsTerminal Z) :
    ¬ HasEquivalenceHornLifts (hZ.from Export.asymmetricComplex) := fun h ↦
  Export.EquivalenceHornFillersSanity.not_hasEquivalenceHornFillers_asymmetric
    ((hasEquivalenceHornFillers_iff hZ).2 h)

/-- An edge lifts along a Kan fibration when one of its ends does. -/
private theorem exists_edge_lift (p : X ⟶ Y) (hp : modelCategoryQuillen.J.{u}.rlp p) {i j : Fin 2}
    (hij : j ≠ i) (x : X _⦋0⦌) (e : Y _⦋1⦌) (he : Y.δ j e = p.app _ x) :
    ∃ e' : X _⦋1⦌, X.δ j e' = x ∧ p.app _ e' = e := by
  have := hp _ (modelCategoryQuillen.horn_ι_mem_J 1 i)
  have sq : CommSq (Λ[1, i].ι ≫ SSet.const x) Λ[1, i].ι p (SSet.yonedaEquiv.symm e) :=
    ⟨horn.hom_ext' fun k hk => by
      obtain rfl : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
      rw [horn.ι_ι_assoc, Category.assoc, const_comp, comp_const, comp_const]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, he]⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι i j hij, Category.assoc,
      sq.fac_left, comp_const, comp_const, yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- A map of simplicial sets preserves edges whose class is an isomorphism. -/
lemma isIso_homMk_app (p : X ⟶ Y) (e : X _⦋1⦌)
    (he : IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' e).toTruncated)) :
    IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (p.app _ e)).toTruncated) := by
  have h : IsIso ((Truncated.mapHomotopyCategory ((truncation 2).map p)).map
    (Truncated.HomotopyCategory.homMk (Edge.mk' e).toTruncated)) := inferInstance
  exact (isIso_homMk_iff ((Edge.mk' e).map p)).2 h

/-- A morphism with a right inverse that has one itself is an isomorphism. -/
lemma isIso_of_right_inverse {C : Type*} [Category* C] {a b : C} {f h : a ⟶ b} {g : b ⟶ a}
    (hf : f ≫ g = 𝟙 a) (hg : g ≫ h = 𝟙 b) : IsIso f := by
  obtain rfl : f = h := by rw [← Category.comp_id f, ← hg, reassoc_of% hf]
  exact ⟨g, hf, hg⟩

/-- If every edge of a class has a right inverse in the class, all of them are equivalences. -/
lemma isIso_homMk_of_right_inverse (S : X _⦋1⦌ → Prop)
    (h : ∀ {x y : X _⦋0⦌} (e : Edge x y), S e.edge →
      ∃ e' : Edge y x, S e'.edge ∧ Nonempty (Edge.CompStruct e e' (Edge.id x)))
    {x y : X _⦋0⦌} (e : Edge x y) (he : S e.edge) :
    IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨e₁, h₁, ⟨c₁⟩⟩ := h e he
  obtain ⟨e₂, -, ⟨c₂⟩⟩ := h e₁ h₁
  exact isIso_of_right_inverse
    ((Truncated.HomotopyCategory.homMk_comp_homMk c₁.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _))
    ((Truncated.HomotopyCategory.homMk_comp_homMk c₂.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _))

/-- A lift of a right inverse of an edge, for a map that lifts the horn with this edge. -/
lemma exists_right_inverse_lift (p : X ⟶ Y)
    {x y : X _⦋0⦌} (e : Edge x y)
    (hp : ∀ (f : (Λ[2, 0] : SSet.{u}) ⟶ X) (k : Δ[2] ⟶ Y), f ≫ p = Λ[2, 0].ι ≫ k →
      f.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by simp)) = e.edge →
      ∃ g : Δ[2] ⟶ X, Λ[2, 0].ι ≫ g = f ∧ g ≫ p = k)
    (t : Y _⦋2⦌) (h₂ : Y.δ 2 t = p.app _ e.edge) (h₁ : Y.δ 1 t = p.app _ (X.σ 0 x)) :
    ∃ (e' : Edge y x) (c : Edge.CompStruct e e' (Edge.id x)), p.app _ c.simplex = t := by
  have hw : stdSimplex.δ 1 ≫ yonedaEquiv.symm e.edge =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm (X.σ 0 x) := yonedaEquiv.injective (by
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, e.src_eq]
    exact (δ_comp_σ_succ_apply (i := 0) x).symm)
  obtain ⟨g, hg, hg'⟩ := hp (horn₂₀.isPushout.{u}.desc _ _ hw) (yonedaEquiv.symm t)
    (horn₂₀.isPushout.hom_ext (by
      rw [IsPushout.inl_desc_assoc, horn.ι_ι_assoc]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h₂]) (by
      rw [IsPushout.inr_desc_assoc, horn.ι_ι_assoc]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h₁])) (by
      have he : horn.edge 2 0 0 1 (Fin.zero_le _) (by simp) = yonedaEquiv horn₂₀.ι₀₁.{u} :=
        Subtype.ext (stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl)
      rw [he, ← yonedaEquiv_comp, IsPushout.inl_desc, Equiv.apply_symm_apply])
  have h2 : X.δ 2 (yonedaEquiv g) = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 3) 2 (by simp), Category.assoc, hg,
      IsPushout.inl_desc, Equiv.apply_symm_apply]
  have h1 : X.δ 1 (yonedaEquiv g) = X.σ 0 x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 3) 1 (by simp), Category.assoc, hg,
      IsPushout.inr_desc, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (X.δ 0 (yonedaEquiv g)) ?_ ?_, Edge.CompStruct.mk (yonedaEquiv g) h2 rfl h1, ?_⟩
  · rw [← e.tgt_eq, ← h2]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) (yonedaEquiv g)).symm
  · rw [← δ_comp_σ_self_apply (i := 0) x, Fin.castSucc_zero, ← h1]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) (by decide) (yonedaEquiv g)).symm
  · exact (SSet.yonedaEquiv_comp g p).symm.trans
      ((congrArg SSet.yonedaEquiv hg').trans (Equiv.apply_symm_apply _ _))

/-- Kan fibrations over a quasicategory lift special outer horns. -/
theorem of_rlp [Quasicategory Y] (p : X ⟶ Y) (hp : modelCategoryQuillen.J.{u}.rlp p) :
    HasEquivalenceHornLifts p := by
  have hlift : ∀ (n : ℕ) (i : Fin (n + 2)) (f : (Λ[n + 1, i] : SSet.{u}) ⟶ X) (k : Δ[n + 1] ⟶ Y),
      f ≫ p = Λ[n + 1, i].ι ≫ k → ∃ g : Δ[n + 1] ⟶ X, Λ[n + 1, i].ι ≫ g = f ∧ g ≫ p = k :=
    fun n i f k h ↦ by
      have := hp _ (modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
      exact ⟨(CommSq.mk h).lift, (CommSq.mk h).fac_left, (CommSq.mk h).fac_right⟩
  refine ⟨fun j x e he he' ↦ ?_, fun n f k h _ ↦ hlift (n + 1) _ f k h,
    fun n f k h _ ↦ hlift (n + 1) _ f k h⟩
  obtain ⟨i, hi⟩ := exists_ne j
  obtain ⟨e', h₁, h₂⟩ := exists_edge_lift p hp hi.symm x e he
  refine ⟨e', h₁, h₂, isIso_homMk_of_right_inverse (fun s ↦ IsIso
    (Truncated.HomotopyCategory.homMk (Edge.mk' (p.app _ s)).toTruncated)) (fun {x y} d hd ↦ ?_)
      (Edge.mk' e') (by rw [Edge.mk'_edge, h₂]; exact he')⟩
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk _ hd
  obtain ⟨d', c, hc⟩ := exists_right_inverse_lift p d (fun f k h _ ↦ hlift 1 0 f k h)
    I.homInvId.simplex I.homInvId.d₂ (I.homInvId.d₁.trans (by
      rw [Edge.id_edge, ← δ_naturality_apply, d.src_eq, σ_naturality_apply]))
  refine ⟨d', ?_, ⟨c⟩⟩
  have h : p.app _ d'.edge = I.inv.edge := by
    rw [← c.d₀, δ_naturality_apply, hc, I.homInvId.d₀]
  rw [h]
  exact (isIso_homMk_iff I.inv).2 (isIso_homMk_of_invStruct I.invStructInv)

/-- The pullback to a quasicategory of a map that lifts special outer horns lifts them. -/
theorem of_isPullback [Quasicategory Z] {W : SSet.{u}} {f' : W ⟶ X} {p' : W ⟶ Z} {p : X ⟶ Y}
    {f : Z ⟶ Y} (h : IsPullback f' p' p f) (hp : HasEquivalenceHornLifts p) :
    HasEquivalenceHornLifts p' := by
  have hext : ∀ {n : ℕ} (w w' : W _⦋n⦌), f'.app _ w = f'.app _ w' → p'.app _ w = p'.app _ w' →
      w = w' := fun w w' h₁ h₂ ↦ SSet.yonedaEquiv.symm.injective (h.hom_ext
      (SSet.yonedaEquiv.injective (by simpa [SSet.yonedaEquiv_comp] using h₁))
      (SSet.yonedaEquiv.injective (by simpa [SSet.yonedaEquiv_comp] using h₂)))
  have hpair : ∀ {n : ℕ} (x : X _⦋n⦌) (z : Z _⦋n⦌), p.app _ x = f.app _ z →
      ∃ w : W _⦋n⦌, f'.app _ w = x ∧ p'.app _ w = z := fun x z hxz ↦ by
    have hw : SSet.yonedaEquiv.symm x ≫ p = SSet.yonedaEquiv.symm z ≫ f :=
      SSet.yonedaEquiv.injective (by simpa [SSet.yonedaEquiv_comp] using hxz)
    refine ⟨SSet.yonedaEquiv (h.lift _ _ hw), ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, h.lift_fst, Equiv.apply_symm_apply]
    · rw [← SSet.yonedaEquiv_comp, h.lift_snd, Equiv.apply_symm_apply]
  have hw : ∀ {n : ℕ} (w : W _⦋n⦌), p.app _ (f'.app _ w) = f.app _ (p'.app _ w) := fun w ↦
    ConcreteCategory.congr_hom (congr_app h.w _) w
  have hlift : ∀ {n : ℕ} {i a b : Fin (n + 3)} {hab : a ≤ b} {hc : Finset.card {i, a, b} ≤ n + 2},
      LiftsHornsWithEquivalence p n i a b hab hc → LiftsHornsWithEquivalence p' n i a b hab hc := by
    intro n i a b hab hc hp g k hgk hg
    obtain ⟨l, hl, hl'⟩ := hp (g ≫ f') (k ≫ f) (by rw [Category.assoc, h.w, reassoc_of% hgk])
      (isIso_homMk_app f' _ hg)
    exact ⟨h.lift l k hl', h.hom_ext (by rw [Category.assoc, h.lift_fst, hl])
      (by rw [Category.assoc, h.lift_snd, hgk]), h.lift_snd ..⟩
  refine ⟨fun j w e he he' ↦ ?_, fun n ↦ hlift (hp.right n), fun n ↦ hlift (hp.left n)⟩
  obtain ⟨x, hx, hxe, hx'⟩ := hp.exists_edge_lift j (f'.app _ w) (f.app _ e)
    (by rw [hw, ← he, δ_naturality_apply]) (isIso_homMk_app f e he')
  obtain ⟨e', h₁, h₂⟩ := hpair x e hxe
  refine ⟨e', hext _ _ ((δ_naturality_apply f' j e').trans (by rw [h₁, hx]))
    ((δ_naturality_apply p' j e').trans (by rw [h₂, he])), h₂, isIso_homMk_of_right_inverse
      (fun s ↦ IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (f'.app _ s)).toTruncated) ∧
        IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (p'.app _ s)).toTruncated))
      (fun {v v'} d hd ↦ ?_) (Edge.mk' e') ?_⟩
  · obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk _ hd.2
    obtain ⟨x', c, hc⟩ := exists_right_inverse_lift p (d.map f') (fun g k hgk hg ↦
      hp.left 0 g k hgk (by rw [hg]; exact hd.1)) (f.app _ I.homInvId.simplex) (by
        rw [← δ_naturality_apply, I.homInvId.d₂]
        exact (hw _).symm) (by
        rw [← δ_naturality_apply, I.homInvId.d₁, Edge.id_edge, ← δ_naturality_apply, d.src_eq,
          σ_naturality_apply, σ_naturality_apply, hw])
    obtain ⟨t, ht, ht'⟩ := hpair c.simplex I.homInvId.simplex hc
    have h2 : W.δ 2 t = d.edge := hext _ _
      (by rw [δ_naturality_apply, ht, c.d₂, Edge.map_edge])
      (by rw [δ_naturality_apply, ht', I.homInvId.d₂, Edge.mk'_edge])
    have h1 : W.δ 1 t = W.σ 0 v := hext _ _
      (by rw [δ_naturality_apply, ht, c.d₁, Edge.id_edge, σ_naturality_apply])
      (by rw [δ_naturality_apply, ht', I.homInvId.d₁, Edge.id_edge, σ_naturality_apply,
        ← δ_naturality_apply, d.src_eq])
    have hx'' : f'.app _ (W.δ 0 t) = x'.edge := by rw [δ_naturality_apply, ht, c.d₀]
    have hz'' : p'.app _ (W.δ 0 t) = I.inv.edge := by
      rw [δ_naturality_apply, ht', I.homInvId.d₀]
    have hS : IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (f'.app _ (W.δ 0 t))).toTruncated) ∧
        IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (p'.app _ (W.δ 0 t))).toTruncated) := by
      rw [hx'', hz'']
      have h₀ : IsIso (Truncated.HomotopyCategory.homMk (d.map f').toTruncated) :=
        (isIso_homMk_iff (d.map f')).1 hd.1
      have h₁ := (Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated).trans
        (Truncated.HomotopyCategory.homMk_id _)
      exact ⟨(isIso_homMk_iff x').2 (IsIso.eq_inv_of_hom_inv_id h₁ ▸ inferInstance),
        (isIso_homMk_iff I.inv).2 (isIso_homMk_of_invStruct I.invStructInv)⟩
    refine ⟨Edge.mk (W.δ 0 t) ?_ ?_, hS, ⟨Edge.CompStruct.mk t h2 rfl h1⟩⟩
    · rw [← d.tgt_eq, ← h2]
      exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm
    · rw [← δ_comp_σ_self_apply (i := 0) v, Fin.castSucc_zero, ← h1]
      exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) (by decide) t).symm
  · rw [Edge.mk'_edge, h₁, h₂]
    exact ⟨hx', he'⟩

section Preorder

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- Edges of the nerve of a preorder with the same ends are equal. -/
private lemma nerve_edge_ext {e e' : (nerve Q) _⦋1⦌} (h₁ : (nerve Q).δ 1 e = (nerve Q).δ 1 e')
    (h₀ : (nerve Q).δ 0 e = (nerve Q).δ 0 e') : e = e' :=
  congrArg Edge.edge (nerve.homEquiv.injective (Subsingleton.elim
    (nerve.homEquiv (Edge.mk e h₁ h₀)) (nerve.homEquiv (Edge.mk e' rfl rfl))))

/-- An edge of the nerve of a preorder that goes both ways is an equivalence. -/
private lemma isIso_homMk_of_le {x y : (nerve Q) _⦋0⦌} (e : Edge x y)
    (h : nerveEquiv y ≤ nerveEquiv x) :
    IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  let e' : Edge y x := nerve.homEquiv.symm (homOfLE h)
  have key : ∀ {x y : (nerve Q) _⦋0⦌} (e : Edge x y) (e' : Edge y x),
      Truncated.HomotopyCategory.homMk e.toTruncated ≫
        Truncated.HomotopyCategory.homMk e'.toTruncated = 𝟙 _ := fun {x y} e e' ↦ by
    obtain ⟨c⟩ := (nerve_nonempty_compStruct_iff e e' (Edge.id x)).2 (Subsingleton.elim _ _)
    rw [Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated, Edge.toTruncated_id]
    exact Truncated.HomotopyCategory.homMk_id _
  exact ⟨_, key e e', key e' e⟩

/-- The map of nerves of a monotone map `g` lifts special outer horns exactly if every element that
is equivalent to a value `g x` is a value at an element equivalent to `x`. -/
theorem nerveMap_iff {g : P → Q} (hg : Monotone g) :
    HasEquivalenceHornLifts (nerveMap hg.functor) ↔
      ∀ x y, g x ≤ y → y ≤ g x → ∃ x', x ≤ x' ∧ x' ≤ x ∧ g x' = y := by
  have hv : ∀ v : (nerve P) _⦋0⦌, nerveEquiv ((nerveMap hg.functor).app _ v) = g (nerveEquiv v) :=
    fun _ ↦ rfl
  have hle : ∀ e : (nerve P) _⦋1⦌, nerveEquiv ((nerve P).δ 1 e) ≤ nerveEquiv ((nerve P).δ 0 e) :=
    nerve_le_of_edge (𝟙 (nerve P))
  have hle' : ∀ e : (nerve Q) _⦋1⦌, nerveEquiv ((nerve Q).δ 1 e) ≤ nerveEquiv ((nerve Q).δ 0 e) :=
    nerve_le_of_edge (𝟙 (nerve Q))
  constructor
  · intro h x y h₁ h₂
    let e : Edge (nerveEquiv.symm (g x)) (nerveEquiv.symm y) := nerve.homEquiv.symm (homOfLE h₁)
    obtain ⟨e', h', he, he'⟩ := h.exists_edge_lift 1 (nerveEquiv.symm x) e.edge e.src_eq
      (isIso_homMk_of_le (Edge.mk' e.edge) (by rw [e.src_eq, e.tgt_eq]; exact h₂))
    refine ⟨nerveEquiv ((nerve P).δ 0 e'), ?_, ?_, ?_⟩
    · have := hle e'
      rwa [h'] at this
    · have := Export.EquivalenceHornFillersSanity.le_of_isIso_homMk _ he'
      rwa [h'] at this
    · rw [← hv, δ_naturality_apply, he, e.tgt_eq, Equiv.apply_symm_apply]
  · intro h
    have hk := Export.EquivalenceHornFillersSanity.hasEquivalenceHornFillers_nerve (P := P)
    refine ⟨fun j x e he he' ↦ ?_, fun n f b hb hf ↦ ?_, fun n f b hb hf ↦ ?_⟩
    · have h₁ := hle' e
      have h₂ := Export.EquivalenceHornFillersSanity.le_of_isIso_homMk _ he'
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [he, hv] at h₁ h₂
        obtain ⟨x', hx, hx', hgx⟩ := h _ _ h₂ h₁
        let e' : Edge (nerveEquiv.symm x') x := nerve.homEquiv.symm (homOfLE hx')
        refine ⟨e'.edge, e'.tgt_eq, nerve_edge_ext ?_ ?_, (isIso_homMk_iff e').2
          (isIso_homMk_of_le e' hx)⟩
        · rw [← δ_naturality_apply, e'.src_eq]
          exact nerveEquiv.injective hgx
        · rw [← δ_naturality_apply, e'.tgt_eq, he]
      · rw [he, hv] at h₁ h₂
        obtain ⟨x', hx, hx', hgx⟩ := h _ _ h₁ h₂
        let e' : Edge x (nerveEquiv.symm x') := nerve.homEquiv.symm (homOfLE hx)
        refine ⟨e'.edge, e'.src_eq, nerve_edge_ext ?_ ?_, (isIso_homMk_iff e').2
          (isIso_homMk_of_le e' hx')⟩
        · rw [← δ_naturality_apply, e'.src_eq, he]
        · rw [← δ_naturality_apply, e'.tgt_eq]
          exact nerveEquiv.injective hgx
    · obtain ⟨k, rfl⟩ := hk.2 n f hf
      refine ⟨k, rfl, nerve_hom_ext fun x ↦ ?_⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      exact ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌)) (hornVertex n (Fin.last _) i)
    · obtain ⟨k, rfl⟩ := hk.1 n f hf
      refine ⟨k, rfl, nerve_hom_ext fun x ↦ ?_⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      exact ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌)) (hornVertex n 0 i)

/-- The inclusion of a point into two equivalent points does not lift special outer horns. -/
theorem not_nerveMap_point : ∃ (Q : Type) (_ : Preorder Q) (g : Unit → Q) (hg : Monotone g),
    ¬ HasEquivalenceHornLifts (nerveMap hg.functor) := by
  let _ : Preorder Bool := Preorder.lift fun _ ↦ ()
  refine ⟨Bool, inferInstance, fun _ ↦ true, fun _ _ _ ↦ le_rfl, fun h ↦ ?_⟩
  obtain ⟨_, -, -, h⟩ := (nerveMap_iff _).1 h () false (le_rfl : () ≤ ()) (le_rfl : () ≤ ())
  exact Bool.noConfusion h

end Preorder

/-- The inclusion of a vertex into the simplicial set of `2`-cocycles does not lift special left
horns. -/
theorem not_const_twoCocycles (v : (twoCocycles : SSet.{0}) _⦋0⦌) :
    ¬ HasEquivalenceHornLifts (const v : (Δ[0] : SSet.{0}) ⟶ (twoCocycles : SSet.{0})) := by
  intro H
  obtain ⟨g, -, hg⟩ := H.left 0 (const (stdSimplex.obj₀Equiv.symm 0))
    (SSet.yonedaEquiv.symm twoCocyclesTop) (twoCocycles_hom_ext_of_hasDimensionLT _ _) inferInstance
  have h : SSet.yonedaEquiv (const v : Δ[2] ⟶ (twoCocycles : SSet.{0})) = twoCocyclesTop :=
    (SSet.yonedaEquiv.eq_symm_apply).1 ((comp_const _ _).symm.trans hg)
  have h₀ : (SSet.yonedaEquiv (const v : Δ[2] ⟶ (twoCocycles : SSet.{0}))).1.1 OrderHom.id =
      false := v.1.2 _ fun h ↦ absurd (@h 0 1 (Subsingleton.elim (α := Fin 1) _ _)) (by decide)
  have h₁ : twoCocyclesTop.1.1 OrderHom.id = true :=
    decide_eq_true (p := Function.Injective (OrderHom.id : Fin 3 →o Fin 3)) fun _ _ e ↦ e
  exact Bool.false_ne_true ((h₀.symm.trans (congrArg (fun c ↦ c.1.1 OrderHom.id) h)).trans h₁)

end Published3.HasEquivalenceHornLiftsSanity
